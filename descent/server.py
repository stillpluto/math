"""本机网页和逐状态证明搜索流，只依赖 Python 标准库。"""
import json
import time
import webbrowser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import urlsplit

from . import DEFAULT_DEPTH
from .algebra import parse
from .entry import EntryError
from .facts import RULES
from .geometry import Triangle, parse_draft, parse_math
from .logic import ALL_RULES
from .prover import prove_problem
from .report import markdown, totals
from .search import search


STATIC_ROOT = Path(__file__).with_name('static')
STATIC_FILES = {
    '/': ('index.html', 'text/html; charset=utf-8'),
    '/app.js': ('app.js', 'text/javascript; charset=utf-8'),
    '/tree.js': ('tree.js', 'text/javascript; charset=utf-8'),
    '/triangle.js': ('triangle.js', 'text/javascript; charset=utf-8'),
    '/math.js': ('math.js', 'text/javascript; charset=utf-8'),
    '/style.css': ('style.css', 'text/css; charset=utf-8'),
}
MAX_BODY = 8192
MAX_VISITS = 50_000
MAX_SECONDS = 30
MAX_STREAM_BYTES = 32 * 1024 * 1024


class SearchLimit(RuntimeError):
    pass


def _encode(data):
    return json.dumps(data, ensure_ascii=False, separators=(',', ':')).encode('utf-8')


def _options(data, *, general=False):
    if not isinstance(data, dict):
        raise ValueError('请求需要 JSON 对象')
    goal = data.get('goal')
    if not isinstance(goal, str) or len(goal) > 256:
        raise ValueError('命题需要 256 字符以内的文本')
    if general:
        statement = {'problem': parse_math(goal, data.get('given', ''), data.get('domain', 'real'))}
    else:
        original = parse(goal)
        if any(k > 100 for _, k in original.powers):
            raise ValueError('网页支持的指数范围是 2 至 100')
        statement = {'source': str(original)}
    depth = data.get('max_depth')
    if type(depth) is not int or not 0 <= depth <= 30:
        raise ValueError('深度需要 0 至 30 的整数')
    rules = data.get('rules')
    allowed = ALL_RULES if general else RULES
    if not isinstance(rules, list) or any(not isinstance(r, str) or r not in allowed for r in rules):
        raise ValueError('规则需要由可用规则代码组成的列表')
    generalize, reverse = data.get('generalize'), data.get('reverse')
    if type(generalize) is not bool or type(reverse) is not bool:
        raise ValueError('generalize 和 reverse 需要布尔值')
    return {**statement, 'max_depth': depth, 'rules': frozenset(rules),
            'generalize': generalize, 'reverse': reverse}


class SearchHandler(BaseHTTPRequestHandler):
    def setup(self):
        self.request.settimeout(5)
        super().setup()

    def _reply(self, status, data, content_type):
        self.send_response(status)
        self.send_header('Content-Type', content_type)
        self.send_header('Content-Length', str(len(data)))
        self.send_header('Cache-Control', 'no-store')
        self.end_headers()
        self.wfile.write(data)

    def _json(self, status, data):
        self._reply(status, _encode(data), 'application/json; charset=utf-8')

    def do_GET(self):
        path = urlsplit(self.path).path
        if path in ('/api/config', '/api/methods'):
            codes = ALL_RULES if path == '/api/methods' else RULES
            self._json(200, {'rules': sorted(codes), 'defaultDepth': DEFAULT_DEPTH})
            return
        if path in STATIC_FILES:
            name, content_type = STATIC_FILES[path]
            try:
                data = (STATIC_ROOT / name).read_bytes()
            except FileNotFoundError:
                pass
            else:
                self._reply(200, data, content_type)
                return
        self._json(404, {'error': '资源不存在'})

    def do_POST(self):
        path = urlsplit(self.path).path
        if path not in ('/api/search', '/api/prove', '/api/parse'):
            self._json(404, {'error': '接口不存在'})
            return
        try:
            try:
                length = int(self.headers.get('Content-Length', '0'))
            except ValueError:
                raise ValueError('请求长度格式错误') from None
            if not 0 < length <= MAX_BODY:
                raise ValueError('请求大小超出限制或为空')
            body = self.rfile.read(length)
            if len(body) != length:
                raise ValueError('请求内容不完整')
            try:
                data = json.loads(body)
            except (ValueError, UnicodeError, RecursionError):
                raise ValueError('请求 JSON 格式错误') from None
            if path == '/api/parse':
                problem = parse_draft(data)
                header = problem.header()
                # 预览与最终提交使用同一份规范题目，此处不运行证明搜索。
                self._json(200, {'kind': 'geometry' if isinstance(problem, Triangle) else 'algebra',
                                 'domain': problem.domain, 'given': header['given'], 'goal': header['goal']})
                return
            options = _options(data, general=path == '/api/prove')
        except EntryError as error:
            self._json(400, {'error': str(error), 'field': error.field,
                             'suggest_domain': error.suggest_domain})
            return
        except (ValueError, OSError) as error:
            self._json(400, {'error': str(error)})
            return
        self._search(options)

    def _search(self, options):
        self.send_response(200)
        self.send_header('Content-Type', 'application/x-ndjson; charset=utf-8')
        self.send_header('Cache-Control', 'no-store')
        self.send_header('Connection', 'close')
        self.end_headers()
        self.close_connection = True

        started = time.monotonic()
        visits = size = 0

        def write(event):
            self.wfile.write(_encode(event) + b'\n')
            self.wfile.flush()

        def emit(event):
            nonlocal visits, size
            if event['type'] == 'visit':
                visits += 1
            if visits > MAX_VISITS:
                raise SearchLimit(f'单次网页搜索最多访问 {MAX_VISITS:,} 个状态')
            if time.monotonic() - started > MAX_SECONDS:
                raise SearchLimit(f'单次网页搜索最多运行 {MAX_SECONDS} 秒')
            data = _encode(event) + b'\n'
            size += len(data)
            if size > MAX_STREAM_BYTES:
                raise SearchLimit(f'搜索过程超过 {MAX_STREAM_BYTES // (1024 * 1024)} MiB 的网页流量预算')
            # 每个事件都及时发送，也借此在浏览器关闭连接时退出搜索。
            self.wfile.write(data)
            self.wfile.flush()

        try:
            general = 'problem' in options
            result = (prove_problem if general else search)(**options, on_event=emit)
            elapsed = round((time.monotonic() - started) * 1000)
            if general:
                report = result['markdown']
            else:
                report = markdown(result) if result['certificate'] else None
            emit({'type': 'done', 'status': result['status'],
                  'certificate': result['certificate'],
                  'markdown': report,
                  **({'diagram': result['diagram']} if 'diagram' in result else {}),
                  **({'counterexample': result['counterexample']} if general else {}),
                  'depth': result.get('depth'), 'totals': totals(result),
                  'elapsed_ms': elapsed, 'exhausted': result.get('exhausted', False),
                  'blockers': result['blockers']})
        except OSError:
            # 不再尝试搜索或发送结果，连接已经无法继续写入。
            return
        except Exception as error:
            try:
                write({'type': 'error', 'error': f'搜索终止：{error}'})
            except OSError:
                return


def serve(port=0, *, open_browser=False):
    if not 0 <= port <= 65535:
        raise ValueError('端口需要在 0 至 65535 之间')
    with ThreadingHTTPServer(('127.0.0.1', port), SearchHandler) as server:
        url = f'http://127.0.0.1:{server.server_port}/'
        print(f'证明搜索器已启动：{url}', flush=True)
        if open_browser:
            webbrowser.open(url)
        try:
            server.serve_forever()
        except KeyboardInterrupt:
            pass
