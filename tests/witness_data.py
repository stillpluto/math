"""量化搜索回归题，来自清理前的 witness_benchmark。"""
MAIN_PROBLEMS = [
    {"case_id": "main-01", "id": 1, "suite": "main", "expected": "true",
     "name": "裴蜀定理（二元一次丢番图方程可解性定理）", "domain": "integer",
     "given": ["a!=0 ∨ b!=0"],
     "goal": "((exists x: exists y: a*x+b*y=c) => gcd(a,b)|c) ∧ (gcd(a,b)|c => exists x: exists y: a*x+b*y=c)"},
    {"case_id": "main-09", "id": 9, "suite": "main", "expected": "true",
     "name": "佩尔方程解存在性定理", "domain": "positive",
     "given": ["forall t: D!=t^2"],
     "goal": "exists x: exists y: x^2-D*y^2=1"},
    {"case_id": "main-10", "id": 10, "suite": "main", "expected": "true",
     "name": "拉格朗日四平方和定理", "domain": "natural",
     "given": [],
     "goal": "exists a: exists b: exists c: exists d: a^2+b^2+c^2+d^2=n"},
]
