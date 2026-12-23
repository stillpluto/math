"""CLI --discover 显式实验入口的子进程测试（自拟小题，临时文件）。

覆盖：分类条件与各支见证、联合使用的中间关系等终局事实说明（及直证、
未用记录不冒充新事实）、重复 --given 换行语义、原题为真/为假、改条件
与改域、UNKNOWN 不生成证书、伪证与证书声明冒充、与预设表示法/旧库/
不兼容选项互斥、默认旧行为不变，以及新进程仅用 qcheck.verify(qrep=False)
独立复验且不导入搜索器。
"""
import copy
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from descent import __main__ as cli

ROOT = Path(__file__).resolve().parents[1]

QUANT_GOAL = 'exists w. w>=0 and w*w=u*u'
ORD_GOAL = 's*s>=t*t'
ORD_GIVEN = ('s>=t', 't>=0')


class DiscoverCliTests(unittest.TestCase):
    def setUp(self):
        self._td = tempfile.TemporaryDirectory()
        self.addCleanup(self._td.cleanup)
        self.dir = Path(self._td.name)

    def run_cli(self, *argv):
        return subprocess.run([sys.executable, '-B', '-m', 'descent', *argv],
                              cwd=str(ROOT), capture_output=True, text=True,
                              timeout=120)

    def prove_discover(self, goal, *extra, name='proof.json'):
        cert = self.dir / name
        out = self.run_cli('candidate', goal, *extra, '--discover',
                           '--proof', str(cert))
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        self.assertTrue(cert.exists())
        return cert, out

    def given_args(self, *givens):
        args = []
        for given in givens:
            args += ['--given', given]
        return args

    def test_help_mentions_quantified_polynomial_syntax(self):
        for cmd in ('candidate', 'inspect'):
            with self.subTest(cmd=cmd):
                out = self.run_cli(cmd, '--help')
                self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
                flat = ' '.join(out.stdout.split())
                self.assertIn('--discover', flat)
                self.assertIn('参数量化/多项式语法', flat)

    def test_quantified_branch_prove_verify_and_final_line(self):
        cert_path = self.dir / 'quant.json'
        md_path = self.dir / 'quant.md'
        out = self.run_cli('candidate', QUANT_GOAL, '--discover',
                           '--proof', str(cert_path),
                           '--markdown', str(md_path))
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        self.assertIn('证明候选，未经 Lean 核验', out.stdout)
        # 分类条件与各支见证按语义核对：同一特征量的非负支取其本身，
        # 负支取其相反数；内部特征字母与原题不同，须注明按证书记号。
        self.assertIn('按证书记号，', out.stdout)
        lines = out.stdout.splitlines()
        ge_line = next(line for line in lines if '>=0 时取' in line)
        lt_line = next(line for line in lines if '<0 时取' in line)
        cond_ge, witness_ge = ge_line.split('>=0 时取 ')
        cond = cond_ge.split('，')[-1]
        cond_lt, witness_lt = lt_line.split('<0 时取 ')
        self.assertEqual(witness_ge, cond)
        self.assertEqual(cond_lt, cond)
        self.assertEqual(witness_lt, '-' + cond)
        self.assertNotIn('自动动作', out.stdout)
        self.assertNotIn('预设表示法实验', out.stdout)
        self.assertTrue(md_path.exists())
        self.assertIn('证明候选，未经 Lean 核验', md_path.read_text(encoding='utf-8'))
        cert = json.loads(cert_path.read_text(encoding='utf-8'))
        self.assertEqual(set(cert), {'goal', 'given', 'domain', 'proof'})
        self.assertEqual((cert['goal'], cert['given'], cert['domain']),
                         (QUANT_GOAL, '', 'real'))
        replay = self.run_cli('inspect', QUANT_GOAL, str(cert_path), '--discover')
        self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
        self.assertIn('Python 预检通过。证明候选，未经 Lean 核验。', replay.stdout)

    def test_ordinary_atom_repeated_given_and_verify(self):
        cert_path, out = self.prove_discover(
            ORD_GOAL, *self.given_args(*ORD_GIVEN), name='ordinary.json')
        self.assertIn('证明候选，未经 Lean 核验', out.stdout)
        # 输出的是实际进入证明的中间关系本身，不是内部标签。
        self.assertIn('s^2 - 2*s*t + t^2>=0', out.stdout)
        self.assertIn('s*t - t^2>=0', out.stdout)
        self.assertNotIn('自动动作', out.stdout)
        self.assertNotIn('原子联合组合', out.stdout)
        cert = json.loads(cert_path.read_text(encoding='utf-8'))
        # 重复 --given 按换行拼接，证书如实记录用户给出的条件串。
        self.assertEqual(cert['given'], 's>=t\nt>=0')
        self.assertEqual(set(cert), {'goal', 'given', 'domain', 'proof'})
        replay = self.run_cli('inspect', ORD_GOAL, str(cert_path),
                              *self.given_args(*ORD_GIVEN), '--discover')
        self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
        self.assertIn('Python 预检通过。证明候选，未经 Lean 核验。', replay.stdout)
        # 改条件：少给一条条件时按用户输入核验必须拒绝（不得用证书自带条件）。
        changed = self.run_cli('inspect', ORD_GOAL, str(cert_path),
                               '--given', 's>=t', '--discover')
        self.assertEqual(changed.returncode, 2, changed.stdout + changed.stderr)
        self.assertIn('错误', changed.stderr)
        self.assertNotIn('预检通过', changed.stdout)
        # 改域：变量范围与证书不一致同样拒绝。
        wrong_domain = self.run_cli('inspect', ORD_GOAL, str(cert_path),
                                    *self.given_args(*ORD_GIVEN),
                                    '--domain', 'integer', '--discover')
        self.assertEqual(wrong_domain.returncode, 2,
                         wrong_domain.stdout + wrong_domain.stderr)
        self.assertIn('错误', wrong_domain.stderr)

    def test_trichotomy_zero_branch_contradicts_premise(self):
        # 前提已排除零时零支不可达：只说明与前提矛盾，不展示任一见证值；
        # 正负两支方向须与各自条件相符。换名后结论同样成立，不依赖具体
        # 参数名或引擎碰巧选中的见证系数。
        for p in ('m', 'k'):
            with self.subTest(param=p):
                goal = f'exists y. y>0 and y*y={p}*{p}'
                cert_path, out = self.prove_discover(
                    goal, '--given', f'{p}!=0', name=f'trichotomy-{p}.json')
                self.assertIn(f'{p}>0 时取 {p}', out.stdout)
                self.assertIn(f'{p}=0 时与前提矛盾', out.stdout)
                self.assertNotIn(f'{p}=0 时取', out.stdout)
                self.assertIn(f'{p}<0 时取 -{p}', out.stdout)
                replay = self.run_cli('inspect', goal, str(cert_path),
                                      '--given', f'{p}!=0', '--discover')
                self.assertEqual(replay.returncode, 0,
                                 replay.stdout + replay.stderr)
                # 篡改真实构造支的见证后按原题独立核验必须拒绝。
                cert = json.loads(cert_path.read_text(encoding='utf-8'))

                def tamper(node):
                    if isinstance(node, dict):
                        if node.get('rule') == 'exists_intro' \
                                and isinstance(node.get('proof'), dict) \
                                and node['proof'].get('rule') != 'false_elim':
                            node['witness'] = {'': '1'}
                            return True
                        return any(tamper(v) for v in node.values())
                    if isinstance(node, list):
                        return any(tamper(v) for v in node)
                    return False

                self.assertTrue(tamper(cert['proof']['tree']))
                bad_path = self.dir / f'trichotomy-{p}-bad.json'
                bad_path.write_text(json.dumps(cert, ensure_ascii=False),
                                    encoding='utf-8')
                bad = self.run_cli('inspect', goal, str(bad_path),
                                   '--given', f'{p}!=0', '--discover')
                self.assertEqual(bad.returncode, 2, bad.stdout + bad.stderr)
                self.assertIn('错误', bad.stderr)

    def test_direct_atom_not_presented_as_new_relation(self):
        # 一步直证的关系与目标等价，不作为新的中间关系展示。
        goal = 'p*r>=q*r'
        _, out = self.prove_discover(goal, '--given', 'p>=q', '--given', 'r>=0',
                                     '--domain', 'integer', name='direct.json')
        self.assertIn('证明候选，未经 Lean 核验', out.stdout)
        self.assertNotIn('中间关系', out.stdout)
        self.assertNotIn('按证书记号', out.stdout)

    def test_local_witness_without_final_used_record_shows_nothing(self):
        # 局部见证直接闭合时 final_used 为空、统计里只有计数，不凭计数渲染。
        goal = 'exists y. y>a and y<b'
        cert_path, out = self.prove_discover(goal, '--given', 'a<b',
                                             name='local.json')
        self.assertNotIn('中间关系', out.stdout)
        self.assertNotIn('局部见证', out.stdout)
        self.assertNotIn('按证书记号', out.stdout)
        replay = self.run_cli('inspect', goal, str(cert_path),
                              '--given', 'a<b', '--discover')
        self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)

    def test_false_original_changed_domain_and_condition(self):
        # 原题为假：实数域下该命题有反例，生成并复验反例证书。
        goal = 'n^2>=n'
        cert_path, out = self.prove_discover(goal, name='false.json')
        self.assertIn('反例候选', out.stdout)
        cert = json.loads(cert_path.read_text(encoding='utf-8'))
        self.assertEqual(cert['proof']['kind'], 'counterexample')
        replay = self.run_cli('inspect', goal, str(cert_path), '--discover')
        self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
        self.assertIn('Python 预检通过。反例候选，未经 Lean 核验。', replay.stdout)
        # 改域：同一原式在整数域成立。
        _, out_int = self.prove_discover(goal, '--domain', 'integer',
                                         name='int.json')
        self.assertIn('证明候选，未经 Lean 核验', out_int.stdout)
        # 改条件：去掉非负条件后同一结论变为可否证，不沿用已证结论。
        _, out_changed = self.prove_discover(ORD_GOAL, '--given', 's>=t',
                                             name='changed.json')
        self.assertIn('反例候选', out_changed.stdout)

    def test_discover_rejected_request_exit2_default_keeps_unknown(self):
        # 显式 --discover 收到 qsearch 的“拒绝：”无效请求走错误通道退出 2，
        # 不冒充普通 UNKNOWN；默认量化入口保持原来的 UNKNOWN 退出 1。
        goal = 'forall x. foo(x)>=0'
        cert_path = self.dir / 'rejected.json'
        out = self.run_cli('candidate', goal, '--discover', '--proof', str(cert_path))
        self.assertEqual(out.returncode, 2, out.stdout + out.stderr)
        self.assertIn('错误：拒绝：', out.stderr)
        self.assertNotIn('UNKNOWN', out.stdout + out.stderr)
        self.assertFalse(cert_path.exists())
        default = self.run_cli('candidate', goal, '--proof', str(cert_path))
        self.assertEqual(default.returncode, 1, default.stdout + default.stderr)
        self.assertIn('UNKNOWN，拒绝：', default.stdout)
        self.assertFalse(cert_path.exists())

    def test_unknown_does_not_claim_or_write_certificate(self):
        # 仍无法确定的普通输入（四参数区间下界高于上界；联合反证的
        # 参数上限外、旧搜索亦无证明）：退出 1、不宣称已解、不写证书。
        goal = 'exists x: x>=a+b+c+d+2 and x<=a+b+c+d+1'
        cert_path = self.dir / 'unknown.json'
        out = self.run_cli('candidate', goal, '--discover',
                           '--proof', str(cert_path))
        self.assertEqual(out.returncode, 1, out.stdout + out.stderr)
        self.assertIn('UNKNOWN', out.stdout)
        self.assertNotIn('已证明', out.stdout)
        self.assertNotIn('反例候选', out.stdout)
        self.assertFalse(cert_path.exists())

    def test_discover_conflict_counterexample_end_to_end(self):
        # 原精确例：b<=a 时不存在严格介于 a,b 之间的 y。--discover 下
        # 联合矛盾反证给出反例候选（退出 0、写证书），inspect 子命令
        # 与新进程 qcheck(qrep=False) 均须通过；默认（无 --discover）
        # 保持旧 UNKNOWN 行为。
        goal = 'exists y. y>a and y<b'
        cert_path = self.dir / 'conflict.json'
        out = self.run_cli('candidate', goal, '--given', 'b<=a', '--discover',
                           '--proof', str(cert_path))
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        self.assertIn('反例候选', out.stdout)
        self.assertTrue(cert_path.exists())
        cert = json.loads(cert_path.read_text(encoding='utf-8'))
        self.assertEqual((cert['goal'], cert['given'], cert['domain']),
                         (goal, 'b<=a', 'real'))
        self.assertEqual(cert['proof']['kind'], 'counterexample')
        self.assertIn('tree', cert['proof'])
        replay = self.run_cli('inspect', goal, str(cert_path),
                              '--given', 'b<=a', '--discover')
        self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
        self.assertIn('预检通过', replay.stdout)
        # 新进程独立复验（不导入搜索器、qrep=False）。
        verify_code = (
            "import json,sys;"
            "from descent import qcheck;"
            "cert=json.load(open(sys.argv[2]));"
            "assert qcheck.verify(sys.argv[1], cert, given='b<=a',"
            " domain='real', qrep=False) is True;"
            "print('ok')")
        proc = subprocess.run(
            [sys.executable, '-B', '-c', verify_code, goal,
             str(cert_path)],
            cwd=str(ROOT), capture_output=True, text=True, timeout=60)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn('ok', proc.stdout)
        # 错域拒绝：证书声明域与 --domain 不一致。
        wrong = self.run_cli('inspect', goal, str(cert_path),
                             '--given', 'b<=a', '--domain', 'integer',
                             '--discover')
        self.assertEqual(wrong.returncode, 2, wrong.stdout + wrong.stderr)
        self.assertNotIn('预检通过', wrong.stdout)
        # 篡改 env（使已知条件地面为假）拒绝。
        bad = copy.deepcopy(cert)
        bad['proof']['env']['b'] = '1'
        bad_path = self.dir / 'conflict-bad.json'
        bad_path.write_text(json.dumps(bad), encoding='utf-8')
        tampered = self.run_cli('inspect', goal, str(bad_path),
                                '--given', 'b<=a', '--discover')
        self.assertEqual(tampered.returncode, 2,
                         tampered.stdout + tampered.stderr)
        self.assertNotIn('预检通过', tampered.stdout)
        # 旧默认行为：不加 --discover 仍 UNKNOWN、不写证书。
        default_path = self.dir / 'conflict-default.json'
        default = self.run_cli('candidate', goal, '--given', 'b<=a',
                               '--proof', str(default_path))
        self.assertEqual(default.returncode, 1,
                         default.stdout + default.stderr)
        self.assertIn('UNKNOWN', default.stdout)
        self.assertFalse(default_path.exists())

    def test_forged_and_declared_certificate_rejected(self):
        cert_path, _ = self.prove_discover(
            ORD_GOAL, *self.given_args(*ORD_GIVEN), name='good.json')
        cert = json.loads(cert_path.read_text(encoding='utf-8'))

        def tamper(node):
            if isinstance(node, dict):
                if node.get('rule') == 'atom':
                    terms = (node.get('evidence') or {}).get('terms')
                    if terms:
                        terms[0]['coeff'] = '-999'
                        return True
                return any(tamper(v) for v in node.values())
            if isinstance(node, list):
                return any(tamper(v) for v in node)
            return False

        bad = copy.deepcopy(cert)
        self.assertTrue(tamper(bad['proof']['tree']))
        bad_path = self.dir / 'bad.json'
        bad_path.write_text(json.dumps(bad, ensure_ascii=False), encoding='utf-8')
        out = self.run_cli('inspect', ORD_GOAL, str(bad_path),
                           *self.given_args(*ORD_GIVEN), '--discover')
        self.assertEqual(out.returncode, 2, out.stdout + out.stderr)
        self.assertIn('错误', out.stderr)
        self.assertNotIn('预检通过', out.stdout)
        # 证书自称的原题/条件与用户输入不符时，不得按证书声明核验。
        for field, value in (('goal', 's*s>=t*t+1'), ('given', 's>=t')):
            with self.subTest(field=field):
                declared = copy.deepcopy(cert)
                declared[field] = value
                path = self.dir / f'declared-{field}.json'
                path.write_text(json.dumps(declared, ensure_ascii=False),
                                encoding='utf-8')
                out = self.run_cli('inspect', ORD_GOAL, str(path),
                                   *self.given_args(*ORD_GIVEN), '--discover')
                self.assertEqual(out.returncode, 2, out.stdout + out.stderr)
                self.assertIn('错误', out.stderr)

    def test_mutual_exclusion_and_incompatible_options(self):
        cases = [
            (['--experimental-qrep'], '--discover 不能与 --experimental-qrep'),
            (['--library', str(self.dir)], '--library'),
            (['--reverse'], '--reverse'),
            (['--original-only'], '--original-only'),
            (['--depth', '5'], '--depth'),
            (['--disable', 'COMBINE'], 'COMBINE'),
        ]
        for index, (extra, fragment) in enumerate(cases):
            with self.subTest(extra=extra):
                cert_path = self.dir / f'incompat-{index}.json'
                out = self.run_cli('candidate', 'x*x>=0', *extra, '--discover',
                                   '--proof', str(cert_path))
                self.assertEqual(out.returncode, 2, out.stdout + out.stderr)
                self.assertIn(fragment, out.stderr)
                self.assertFalse(cert_path.exists())
        # inspect 侧同样拒绝被裁剪的旧规则（PY/SQ 除外见下）。
        cert_path, _ = self.prove_discover(
            ORD_GOAL, *self.given_args(*ORD_GIVEN), name='禁用.json')
        out = self.run_cli('inspect', ORD_GOAL, str(cert_path),
                           *self.given_args(*ORD_GIVEN),
                           '--disable', 'COMBINE', '--discover')
        self.assertEqual(out.returncode, 2, out.stdout + out.stderr)
        self.assertIn('COMBINE', out.stderr)
        # PY/SQ 属于递降规则集，允许并透传，不误伤不依赖它们的证明。
        py_path, _ = self.prove_discover('x*x>=0', '--disable', 'PY',
                                         name='py.json')
        out = self.run_cli('inspect', 'x*x>=0', str(py_path),
                           '--disable', 'PY', '--discover')
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)

    def test_default_behavior_unchanged(self):
        # 默认 candidate 不开启 discovery：同一量化题不经显式开关仍 UNKNOWN。
        cert_path = self.dir / 'default-quant.json'
        out = self.run_cli('candidate', QUANT_GOAL, '--proof', str(cert_path))
        self.assertEqual(out.returncode, 1, out.stdout + out.stderr)
        self.assertIn('UNKNOWN', out.stdout)
        self.assertFalse(cert_path.exists())
        # 普通候选使用统一多项式证书。
        old_path = self.dir / 'old.json'
        out = self.run_cli('candidate', 'x^2>=0', '--proof', str(old_path))
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        self.assertIn('证明候选，未经 Lean 核验', out.stdout)
        self.assertNotIn('中间关系', out.stdout)
        self.assertNotIn('按证书记号', out.stdout)
        self.assertEqual(json.loads(old_path.read_text(
            encoding='utf-8'))['proof']['rule'], 'sos')
        replay = self.run_cli('inspect', 'x^2>=0', str(old_path))
        self.assertEqual(replay.returncode, 0, replay.stdout + replay.stderr)
        self.assertIn('预检通过', replay.stdout)
        # --discover 核验只接受 qcheck 证书形状，多项式记录如实拒绝。
        strict = self.run_cli('inspect', 'x^2>=0', str(old_path), '--discover')
        self.assertEqual(strict.returncode, 2, strict.stdout + strict.stderr)
        self.assertIn('错误', strict.stderr)

    def test_independent_process_verify_without_search_module(self):
        cert_path, _ = self.prove_discover(
            ORD_GOAL, *self.given_args(*ORD_GIVEN), name='indep.json')
        code = (
            "import json, sys;"
            "from descent import qcheck;"
            "cert = json.load(open(sys.argv[1], encoding='utf-8'));"
            "assert qcheck.verify(sys.argv[2], cert, given=sys.argv[3],"
            " domain=sys.argv[4], qrep=False) is True;"
            "assert 'descent.qsearch' not in sys.modules;"
            "assert 'descent.qrep_search' not in sys.modules;"
            "print('ok')"
        )
        out = subprocess.run(
            [sys.executable, '-B', '-c', code, str(cert_path), ORD_GOAL,
             's>=t\nt>=0', 'real'],
            cwd=str(ROOT), capture_output=True, text=True, timeout=120)
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        self.assertIn('ok', out.stdout)


class DiscoveryLineTests(unittest.TestCase):
    """_discovery_line 只渲染真实入证记录，缺字段或未用记录保守省略。"""

    def result(self, final, status='used_in_final', enabled=True):
        return {'stats': {'discovery': {
            'enabled': enabled, 'status': status, 'final_used': final,
            'explored_unused': [], 'local_used_in_final': 0}}}

    def branch(self, mode, witnesses, condition={'x': '1'}, contradictions=None):
        used = {'condition': condition, 'mode': mode,
                'witnesses': witnesses}
        if contradictions is not None:
            used['contradictions'] = contradictions
        return {'kind': 'branch', 'reason': 'ok', 'used': used}

    def test_dichotomy_and_trichotomy_wording_from_record(self):
        di = cli._discovery_line(
            self.result([self.branch('dichotomy', {
                'ge': {'x': '1'}, 'lt': {'x': '-1'}})]), {'x'})
        self.assertEqual(di, 'x>=0 时取 x\nx<0 时取 -x')
        tri = cli._discovery_line(
            self.result([self.branch('trichotomy', {
                'pos': {'x': '1'}, 'zero': {}, 'neg': {'x': '-1'}})]),
            {'x'})
        # 合法的零见证照常展示为 0。
        self.assertEqual(tri, 'x>0 时取 x\nx=0 时取 0\nx<0 时取 -x')

    def test_contradicted_branch_shows_no_witness_value(self):
        clash = {'branch': {'kind': 'atom', 'poly': {'x': '1'}, 'op': '='},
                 'premise': {'kind': 'atom', 'poly': {'x': '1'}, 'op': '!='}}
        entry = self.branch('trichotomy', {
            'pos': {'x': '1'}, 'zero': {'x': '2'}, 'neg': {'x': '-1'}},
            contradictions={'zero': clash})
        line = cli._discovery_line(self.result([entry]), {'x'})
        self.assertEqual(line, 'x>0 时取 x\nx=0 时与前提矛盾\nx<0 时取 -x')
        self.assertNotIn('2*x', line)
        # 缺少确切分支公式的标记不成立，退回展示原见证。
        weak = self.branch('trichotomy', {
            'pos': {'x': '1'}, 'zero': {'x': '2'}, 'neg': {'x': '-1'}},
            contradictions={'zero': {'premise': clash['premise']}})
        weak_line = cli._discovery_line(self.result([weak]), {'x'})
        self.assertIn('x=0 时取 2*x', weak_line)

    def test_cert_notation_marked_only_when_letter_differs(self):
        entry = self.branch('dichotomy', {'ge': {'x': '1'}, 'lt': {'x': '-1'}})
        line = cli._discovery_line(self.result([entry]), {'u'})
        self.assertTrue(line.startswith('按证书记号，'), line)
        same = cli._discovery_line(self.result([entry]), {'x'})
        self.assertFalse(same.startswith('按证书记号'), same)

    def test_joint_lists_only_real_new_relations_up_to_three(self):
        def used_entry(source, poly, op):
            return {'source': source, 'coeff': '1', 'poly': poly, 'op': op}
        entry = {'kind': 'atom', 'reason': 'joint_combination',
                 'direct': False,
                 'used': [
                     used_entry('ref0', {'z': '1'}, '>='),
                     used_entry('product_sign', {'xx': '1'}, '>='),
                     used_entry('square', {'zz': '1'}, '>='),
                     used_entry('eq_multiple', {'xy': '1'}, '='),
                     used_entry('forall_instance', {'y': '1'}, '>'),
                     used_entry('product_sign', {'yy': '1'}, '>='),
                 ]}
        line = cli._discovery_line(self.result([entry]), {'x', 'y', 'z'})
        self.assertTrue(line.startswith('中间关系 '), line)
        self.assertIn('x^2>=0', line)
        self.assertIn('x*y=0', line)
        self.assertIn('y>0', line)
        self.assertTrue(line.endswith('等'), line)
        # 原前提、平方工具与被截去的第四条都不冒充新中间关系展示。
        self.assertNotIn('z>=0', line)
        self.assertNotIn('z^2', line)
        self.assertNotIn('y^2', line)

    def test_truncated_relation_letters_do_not_change_cert_notation(self):
        def entry(polys):
            return {'kind': 'atom', 'reason': 'joint_combination',
                    'direct': False,
                    'used': [{'source': 'product_sign', 'coeff': '1',
                              'poly': p, 'op': '>='} for p in polys]}
        # 第四条被截去，其字母 z 不得触发“按证书记号”前缀。
        line = cli._discovery_line(self.result([entry(
            [{'x': '1'}, {'xx': '1'}, {'xxx': '1'}, {'z': '1'}])]), {'x'})
        self.assertTrue(line.endswith('等'), line)
        self.assertFalse(line.startswith('按证书记号'), line)
        # 同样字母若出现在真正展示的关系里，则须注明。
        shown = cli._discovery_line(self.result([entry([{'z': '1'}])]), {'x'})
        self.assertTrue(shown.startswith('按证书记号，'), shown)

    def test_zero_polynomial_relation_is_not_shown(self):
        entry = {'kind': 'atom', 'reason': 'joint_combination',
                 'direct': False,
                 'used': [{'source': 'product_sign', 'coeff': '1',
                           'poly': {}, 'op': '>='}]}
        self.assertIsNone(cli._discovery_line(self.result([entry]), {'x'}))

    def test_unused_direct_and_malformed_records_show_nothing(self):
        branch = self.branch('dichotomy', {'ge': {'x': '1'}, 'lt': {'x': '-1'}})
        explored = self.result([], status='explored_unused')
        explored['stats']['discovery']['explored_unused'] = [branch]
        explored['stats']['discovery']['local_used_in_final'] = 2
        self.assertIsNone(cli._discovery_line(explored, {'x'}))
        direct = {'kind': 'atom', 'reason': 'direct_product_sign',
                  'direct': True,
                  'used': [{'source': 'product_sign', 'coeff': '1',
                            'poly': {'x': '1'}, 'op': '>='}]}
        self.assertIsNone(cli._discovery_line(self.result([direct]), {'x'}))
        missing = self.branch('dichotomy', {'ge': {'x': '1'}})
        self.assertIsNone(cli._discovery_line(self.result([missing]), {'x'}))
        bad_poly = {'kind': 'atom', 'reason': 'joint_combination',
                    'direct': False,
                    'used': [{'source': 'product_sign', 'coeff': '1',
                              'poly': {'x': '0'}, 'op': '>='}]}
        self.assertIsNone(cli._discovery_line(self.result([bad_poly]), {'x'}))
        self.assertIsNone(cli._discovery_line(
            self.result([branch], enabled=False), {'x'}))


if __name__ == '__main__':
    unittest.main()
