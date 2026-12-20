import unittest

from descent.entry import EntryError, normalise_relation, parse_entry, split_text
from descent.statement import parse_problem


class EntryTests(unittest.TestCase):
    def assert_problem(self, expected, **entry):
        problem = parse_entry(**entry)
        self.assertEqual(problem.domain, expected.domain)
        self.assertEqual(problem.names, expected.names)
        self.assertEqual(problem.sums, expected.sums)
        self.assertEqual([s.fact for s in problem.given], [s.fact for s in expected.given])
        self.assertEqual(problem.goal.fact, expected.goal.fact)
        header = problem.header()
        self.assertEqual(problem, parse_problem(header['goal'], header['given'], header['domain']))
        return problem

    def assert_error(self, field, suggest_domain=None, **entry):
        with self.assertRaises(EntryError) as caught:
            parse_entry(**entry)
        self.assertEqual(caught.exception.field, field)
        self.assertEqual(caught.exception.suggest_domain, suggest_domain)
        self.assertTrue(str(caught.exception))

    def test_whole_problem_markers(self):
        expected = parse_problem('a^2>=b^2', 'a>=b,b>=0')
        cases = (
            '已知 a≥b，b≥0，求证 a²≥b²',
            '若 a>=b>=0，则 a^2>=b^2',
            '已知：a≥b 且 b≥0；证明：a²≥b²。',
            'a>=b\nb>=0\na^2>=b^2',
            'ａ＞＝ｂ；ｂ＞＝０：ａ＾２＞＝ｂ＾２',
            *(f'a>=b,b>=0 {arrow} a^2>=b^2' for arrow in ('=>', '⇒', '->', '→', '⊢', ':')),
        )
        for text in cases:
            with self.subTest(text=text):
                self.assert_problem(expected, text=text)

    def test_plain_goal_and_dual_fields(self):
        expected = parse_problem('x^2>=0')
        for text in ('x²≥0', '求证：x^2>=0', '证明 x 的平方不小于 0'):
            self.assert_problem(expected, text=text)
        self.assert_problem(parse_problem('a^2>=b^2', 'a>=b>=0'),
                            given='a>=b>=0', goal='a平方大于等于b平方')
        self.assert_problem(parse_problem('x^3>=0', 'x>=0', 'integer'),
                            given=['x>=0'], goal='x 立方不小于 0', domain='integer')
        self.assert_problem(parse_problem('x^3=x^3'), text='x的三次方等于x的3次方')

    def test_explicit_domain_and_conditions(self):
        self.assert_problem(parse_problem('6|n^3-n', '', 'integer'),
                            text='设 n 为整数，求证 6 整除 n³-n', domain='positive')
        self.assert_problem(parse_problem('6|n^3-n', '', 'integer'),
                            text='设 n 是整数，求证 n³-n 能被 6 整除')
        self.assert_problem(parse_problem('a+b>0', 'a>0,b>0'),
                            text='a,b 均为正实数，证明 a+b>0')
        self.assert_problem(parse_problem('6|n^3-n', '', 'integer'), text='设 n∈ℤ，求证 6|n^3-n')
        self.assert_problem(parse_problem('a*b>=0', 'a>=0,b>=0'),
                            text='设 a,b 为非负实数：a*b>=0')
        self.assert_problem(parse_problem('a+b>0', '', 'positive'),
                            text='令 a、b 都是正整数，求证 a+b>0')
        self.assert_error('text', text='设 a 为整数，b 为实数，求证 a+b>0')
        self.assert_error('text', text='设 n 为整数，求证 n+x>0')
        self.assert_error('text', text='已知 n 为整数且 n 为偶数，求证 n^2>=0')

    def test_suggest_domains_only_when_needed(self):
        self.assert_error('text', suggest_domain='integer', text='6 ∣ n³-n')
        self.assert_error('given', suggest_domain='integer', given='2|n', goal='2|n^2')
        self.assert_error('goal', suggest_domain='natural', goal='sum(k,1,n,k^2)>=0', domain='integer')
        self.assert_error('text', text='设 n 为整数，求证 sum(k,1,n,k)>=0')
        self.assert_problem(parse_problem('6|n^3-n', '', 'natural'),
                            text='n³-n 可以被 6 整除', domain='natural')

    def test_latex(self):
        self.assert_problem(parse_problem('x^2/2>=0'), text=r'$\frac{x^{2}}{2}\geq 0$')
        self.assert_problem(parse_problem('a*b!=0', 'a>0,b>0'),
                            text=r'已知 \(a>0\)，$b>0$，求证 \[a\cdot b\ne0\]')
        self.assert_problem(parse_problem('((a+b)^2)>=0'),
                            text=r'$$\left(a+b\right)^{2}\ge 0$$')
        self.assert_problem(parse_problem('a^2>=b^2', 'a>=b,b>=0'),
                            text=r'$a\geq b,b\geq 0\Rightarrow a^{2}\geq b^{2}$')
        self.assert_problem(parse_problem('x^2/2>=0'), text=r'$\frac{\frac{x^2}{2}}{1}\geq 0$')
        self.assert_problem(parse_problem('x<=1'), goal=r'$x\le 1$')

    def test_sum_conversion(self):
        expected = parse_problem('sum(k,1,n,k^2)=n*(n+1)*(2*n+1)/6', '', 'natural')
        self.assert_problem(expected, text=r'设 n 为自然数，求证 $\sum_{k=1}^{n} k^2=\frac{n(n+1)(2n+1)}{6}$')
        self.assert_problem(parse_problem('sum(k,0,n,k^2+1)>=0', '', 'positive'),
                            goal=r'\sum_{k=0}^{n}(k^2+1)\ge 0', domain='positive')
        self.assert_problem(parse_problem('sum(k,1,n,k^2)>=0', '', 'positive'),
                            goal=r'\sum_{k=1}^{n} k平方大于等于0', domain='positive')
        self.assert_error('goal', suggest_domain='natural', goal=r'\sum_{k=1}^{n} k^2\ge0')
        self.assert_error('goal', goal=r'\sum_{k=1}^{n} k^2+1\ge0', domain='natural')
        self.assert_error('goal', goal=r'\sum_{k=2}^{n} k^2\ge0', domain='natural')

    def test_missing_and_ambiguous_equations(self):
        for text in ('', '已知 a>0', '已知 a>0，求证', '已知 a>0\n求证：', 'a>0 =>',
                     '=> x>0', 'a>0 => x>0 => y>0', 'a>0,b>0', 'a>0 或 b>0，求证 a+b>0',
                     '已知 a>0，请证明 x>0（另需假设 x 为整数）', 'a>0 -> b>0,c>0', 'ab的平方>=0'):
            with self.subTest(text=text):
                self.assert_error('text', text=text)
        self.assert_error('given', given='a(b+1>0', goal='a>0')
        self.assert_error('domain', domain='complex', goal='x>0')
        self.assert_error('given', given=None, goal='x>0')
        self.assert_error('goal', given='a>0', goal='')
        self.assert_error('goal', given='a>0', goal='x>y>0')

    def test_unsupported_functions_and_commands(self):
        for goal in (r'\sqrt{x}\ge0', r'\log x=0', 'sqrt(x)=0', 'sin x=0', 'sinx=0', 'x/y=0',
                     '$x>=0', r'\frac{x}{y}=0', r'x^{y}=1', 'x绝对值大于0', r'\frac{1}{2=0'):
            with self.subTest(goal=goal):
                self.assert_error('goal', goal=goal)
        self.assert_error('given', given=r'\cos x=0', goal='x>=0')

    def test_geometry_reusable_helpers(self):
        self.assertEqual(split_text('已知：AC=3；BC=4，求证：AC²+BC²=AB²'),
                         ('AC=3;BC=4', 'AC^2+BC^2=AB^2'))
        self.assertEqual(normalise_relation(r'$AC^{2}+BC^{2}=AB^{2}$'), 'AC^2+BC^2=AB^2')


if __name__ == '__main__':
    unittest.main()
