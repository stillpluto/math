import http.client
import json
import socket
import tempfile
import threading
import unittest
from collections import defaultdict
from http.server import ThreadingHTTPServer
from pathlib import Path
from unittest.mock import patch

from descent import DEFAULT_DEPTH
from descent.check import verify
from descent.facts import RULES
from descent.logic import ALL_RULES, verify as verify_statement
from descent.report import markdown, totals
from descent.search import search
from descent import server


class ServerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.http = ThreadingHTTPServer(('127.0.0.1', 0), server.SearchHandler)
        cls.thread = threading.Thread(target=cls.http.serve_forever, daemon=True)
        cls.thread.start()

    @classmethod
    def tearDownClass(cls):
        cls.http.shutdown()
        cls.http.server_close()
        cls.thread.join()

    def request(self, method, path, data=None):
        connection = http.client.HTTPConnection('127.0.0.1', self.http.server_port, timeout=8)
        try:
            connection.request(method, path, body=json.dumps(data) if data is not None else None,
                               headers={'Content-Type': 'application/json'})
            response = connection.getresponse()
            return response.status, response.getheader('Content-Type'), response.read()
        finally:
            connection.close()

    def stream(self, **overrides):
        options = self.options(**overrides)
        status, content_type, body = self.request('POST', '/api/search', options)
        self.assertEqual(status, 200)
        self.assertIn('application/x-ndjson', content_type)
        return [json.loads(line) for line in body.splitlines()]

    @staticmethod
    def options(**overrides):
        return {'goal': 'x^4+y^4=z^4', 'max_depth': DEFAULT_DEPTH,
                'rules': sorted(RULES), 'generalize': True, 'reverse': False, **overrides}

    def test_stream_matches_existing_search_and_proof_tree(self):
        for goal in ('x^3+y^3=z^3', 'x^4+y^4=z^4', 'x^4+y^2=z^4'):
            with self.subTest(goal=goal):
                expected = search(goal)
                events = self.stream(goal=goal)
                self.assertEqual(events[0]['type'], 'start')
                self.assertEqual(events[0]['candidates'], expected['candidates'])
                done = events[-1]
                self.assertEqual(done['type'], 'done')
                self.assertEqual(done['status'], 'proved')
                self.assertEqual(done['certificate'], expected['certificate'])
                self.assertEqual(done['depth'], verify(goal, done['certificate']))
                self.assertEqual(done['markdown'], markdown(expected))
                self.assertEqual(done['totals'], totals(expected))
                self.assertEqual(done['blockers'], expected['blockers'])

                last = 0
                round_nodes = {}
                round_count = 0
                kept = []
                for event in events:
                    typ = event['type']
                    if typ == 'round':
                        round_nodes = {}
                    elif typ == 'visit':
                        self.assertGreater(event['id'], last)
                        last = event['id']
                        parent = event['parent']
                        if parent is None:
                            self.assertEqual((event['op'], event['depth']), ('ROOT', 0))
                        else:
                            self.assertEqual(event['depth'], round_nodes[parent]['depth'] + 1)
                        round_nodes[last] = event
                    elif typ in ('blocked', 'backtrack'):
                        self.assertIn(event['id'], round_nodes)
                    elif typ == 'round_end':
                        self.assertEqual(event['counts']['visited'], len(round_nodes))
                        self.assertEqual(event['counts']['visited'], expected['attempts'][round_count]['visited'])
                        round_count += 1
                        kept = event['kept']
                        self.assertTrue(set(kept) <= set(round_nodes))
                self.assertEqual(last, done['totals']['visited'])
                self.assertEqual(round_count, len(expected['attempts']))
                self.assertTrue(kept)

                children = defaultdict(dict)
                for idx in kept:
                    node = round_nodes[idx]
                    self.assertNotIn(node['branch'], children[node['parent']])
                    children[node['parent']][node['branch']] = node
                root, = children[None].values()

                def compare(node, proof):
                    self.assertEqual(node['facts'], proof['facts'])
                    real_branches = {label: p for label, p in proof['branches'].items()
                                     if 'mirror' not in p}
                    self.assertEqual(set(children[node['id']]), set(real_branches))
                    if not proof['branches']:
                        self.assertEqual(node['closure'], proof['action'][0])
                    else:
                        self.assertIsNone(node['closure'])
                    for label, subproof in real_branches.items():
                        child = children[node['id']][label]
                        self.assertEqual(child['op'], proof['action'][0])
                        compare(child, subproof)

                compare(root, done['certificate']['tree'])

    def test_unknown_and_disabled_rules(self):
        for options in ({'goal': 'x^2+y^2=z^2'}, {'max_depth': 0},
                        {'rules': sorted(RULES - {'SQ'})}, {'rules': []},
                        {'rules': sorted(RULES - {'MIN'})}):
            with self.subTest(options=options):
                events = self.stream(**options)
                self.assertEqual(events[0]['type'], 'start')
                done = events[-1]
                self.assertEqual((done['type'], done['status']), ('done', 'unknown'))
                for key in ('certificate', 'markdown', 'depth'):
                    self.assertIsNone(done[key])
                self.assertFalse(any(e['kept'] for e in events if e['type'] == 'round_end'))
                if 'rules' in options and 'MIN' not in options['rules']:
                    self.assertEqual([e['type'] for e in events], ['start', 'done'])
                    self.assertEqual(sum(done['totals'].values()), 0)

    def test_search_options_are_forwarded(self):
        goal = 'x^4+y^4=z^4'
        for overrides in ({'reverse': True}, {'generalize': False}):
            with self.subTest(overrides=overrides):
                expected = search(goal, **overrides)
                events = self.stream(goal=goal, **overrides)
                self.assertEqual(events[0]['candidates'], expected['candidates'])
                self.assertEqual(events[-1]['certificate'], expected['certificate'])
                self.assertEqual(events[-1]['totals'], totals(expected))

    def test_config_and_invalid_input(self):
        status, _, body = self.request('GET', '/api/config')
        self.assertEqual(status, 200)
        self.assertEqual(json.loads(body), {'rules': sorted(RULES), 'defaultDepth': DEFAULT_DEPTH})
        for override in ({'goal': 'x^4 + y'}, {'goal': 'x^101+y^2=z^2'},
                         {'goal': 'x' * 257}, {'max_depth': True}, {'max_depth': 31},
                         {'rules': ['bogus']}, {'rules': 'PY'}, {'reverse': 1}):
            with self.subTest(override=override):
                status, content_type, body = self.request('POST', '/api/search', self.options(**override))
                self.assertEqual(status, 400)
                self.assertIn('application/json', content_type)
                self.assertTrue(json.loads(body)['error'])

    def test_general_problem_stream_and_downloadable_evidence(self):
        status, _, body = self.request('GET', '/api/methods')
        self.assertEqual(status, 200)
        self.assertEqual(set(json.loads(body)['rules']), ALL_RULES)
        cases = [
            ('a^2>=b^2', 'a>=b\nb>=0', 'real', 'proved', {}),
            ('a^2>=b^2', 'a>=b', 'real', 'disproved', {}),
            ('a^2>=b^2', 'a>=b\nb>=0', 'real', 'unknown', {'max_depth': 1}),
            ('sum(i,1,n,i)=n*(n+1)/2', '', 'natural', 'proved', {}),
            ('x^4+y^4!=z^4', '', 'positive', 'proved', {}),
            ('x^4+y^4!=z^4', '', 'positive', 'unknown', {'rules': sorted(ALL_RULES - {'SQ'})}),
        ]
        for goal, given, domain, expected, change in cases:
            with self.subTest(goal=goal, outcome=expected):
                data = self.options(goal=goal, given=given, domain=domain, rules=sorted(ALL_RULES))
                status, content_type, body = self.request('POST', '/api/prove', {**data, **change})
                self.assertEqual(status, 200)
                self.assertIn('application/x-ndjson', content_type)
                events = [json.loads(line) for line in body.splitlines()]
                self.assertEqual(events[0]['goal'], goal)
                visits = 0
                for e in events:
                    if e['type'] == 'round':
                        nodes = {}
                    if e['type'] == 'visit':
                        visits += 1
                        self.assertEqual(e['id'], visits)
                        if e['parent'] is not None:
                            self.assertEqual(e['depth'], nodes[e['parent']]['depth'] + 1)
                        nodes[e['id']] = e
                    if e['type'] == 'round_end':
                        self.assertEqual(e['counts']['visited'], len(nodes))
                        self.assertTrue(set(e['kept']) <= set(nodes))
                result = events[-1]
                self.assertEqual((result['type'], result['status']), ('done', expected))
                self.assertEqual(result['totals']['visited'], visits)
                if expected == 'unknown':
                    self.assertIsNone(result['markdown'])
                    self.assertIsNone(result['certificate'])
                else:
                    depth = verify_statement(goal, result['certificate'], given=given, domain=domain)
                    self.assertEqual(depth, result['depth'])
                    self.assertIn(goal, result['markdown'])
                    self.assertEqual(bool(result['counterexample']), expected == 'disproved')

    def test_general_problem_errors_precede_stream(self):
        for change in ({'goal': 'x/y=1'}, {'domain': 'complex'}, {'given': 'y=1\nx?y'},
                       {'given': None}, {'rules': ['UNKNOWN']}, {'max_depth': -1}):
            data = self.options(goal='x>=0', given='', domain='real', rules=sorted(ALL_RULES))
            status, kind, body = self.request('POST', '/api/prove', {**data, **change})
            self.assertEqual(status, 400)
            self.assertIn('application/json', kind)
            self.assertTrue(json.loads(body)['error'])

    def test_editor_preview_and_search_share_the_same_proposition(self):
        for text, kind in [('已知三角形 ABC，∠C=90°，求证 AC²+BC²=AB²', 'geometry'),
                           ('设 n 为整数，求证 6 整除 n³-n', 'algebra'),
                           (r'若 a\ge b\ge 0，则 a^{2}\ge b^{2}', 'algebra')]:
            with self.subTest(text=text):
                with patch.object(server, 'prove_problem', side_effect=AssertionError('预览不应搜索')):
                    status, _, body = self.request('POST', '/api/parse', {'text': text, 'domain': 'real'})
                self.assertEqual(status, 200)
                preview = json.loads(body)
                self.assertEqual(preview.pop('kind'), kind)
                preview['given'] = '\n'.join(preview['given'])
                options = self.options(**preview, rules=sorted(ALL_RULES))
                status, _, data = self.request('POST', '/api/prove', options)
                self.assertEqual(status, 200)
                result = json.loads(data.splitlines()[-1])
                self.assertEqual(result['status'], 'proved')
                self.assertEqual('diagram' in result, kind == 'geometry')
                self.assertEqual(verify_statement(certificate=result['certificate'], **preview), result['depth'])

    def test_editor_locates_input_errors_and_suggests_domain(self):
        for draft, field, scope in [({'text': '6|n^3-n'}, 'text', 'integer'),
                                    ({'given': 'a>=', 'goal': 'a>=b'}, 'given', None),
                                    ({'text': '已知 △ABC，∠C=90°，求证'}, 'text', None),
                                    ({'given': '△ABC', 'goal': 'AB=DE'}, 'goal', None)]:
            with self.subTest(draft=draft):
                status, _, body = self.request('POST', '/api/parse', draft)
                self.assertEqual(status, 400)
                error = json.loads(body)
                self.assertEqual((error['field'], error['suggest_domain']), (field, scope))

    def test_static_whitelist(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for _, (name, _) in server.STATIC_FILES.items():
                (root / name).write_text(name, encoding='utf-8')
            (root / 'private.txt').write_text('not public', encoding='utf-8')
            with patch.object(server, 'STATIC_ROOT', root):
                for path, (name, content_type) in server.STATIC_FILES.items():
                    self.assertEqual(self.request('GET', path), (200, content_type, name.encode()))
                self.assertEqual(self.request('GET', '/private.txt')[0], 404)
                self.assertEqual(self.request('GET', '/../private.txt')[0], 404)
                (root / 'math.js').unlink()
                self.assertEqual(self.request('GET', '/math.js')[0], 404)

    def test_budget_exhaustion_is_error(self):
        with patch.object(server, 'MAX_VISITS', 1):
            events = self.stream()
        self.assertEqual(events[-1]['type'], 'error')
        self.assertIn('状态', events[-1]['error'])
        self.assertFalse(any(e['type'] == 'done' for e in events))

    def test_open_browser_only_when_requested(self):
        with patch.object(server.ThreadingHTTPServer, 'serve_forever'), \
                patch.object(server.webbrowser, 'open') as open_browser, patch('builtins.print'):
            server.serve(0)
            open_browser.assert_not_called()
            server.serve(0, open_browser=True)
            open_browser.assert_called_once()
            self.assertRegex(open_browser.call_args.args[0], r'^http://127\.0\.0\.1:\d+/$')

    def test_live_flush_and_client_disconnect(self):
        released = threading.Event()
        stopped = threading.Event()
        emitted = []

        def interrupted_search(*, on_event, **options):
            try:
                on_event({'type': 'start', 'goal': options['source'], 'candidates': []})
                if not released.wait(3):
                    return
                # 确认客户端断开后，写入错误停止这次搜索，而非等到预算耗尽。
                for _ in range(100):
                    on_event({'type': 'blocked', 'id': 1, 'op': 'PY', 'reason': 'x' * 2048})
                    emitted.append(1)
            finally:
                stopped.set()

        body = json.dumps(self.options()).encode()
        request = (b'POST /api/search HTTP/1.0\r\n'
                   + f'Content-Length: {len(body)}\r\n\r\n'.encode() + body)
        with patch.object(server, 'search', interrupted_search):
            with socket.create_connection(('127.0.0.1', self.http.server_port), timeout=4) as conn:
                conn.sendall(request)
                data = b''
                while b'"type":"start"' not in data:
                    chunk = conn.recv(4096)
                    self.assertTrue(chunk)
                    data += chunk
                self.assertFalse(stopped.is_set())
                conn.shutdown(socket.SHUT_RDWR)
            released.set()
            self.assertTrue(stopped.wait(4))
            self.assertLess(len(emitted), 100)
        self.assertEqual(self.stream(max_depth=0)[-1]['type'], 'done')


if __name__ == '__main__':
    unittest.main()
