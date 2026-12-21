"""第七阶段盲测丢番图题：未针对性开发，只给原始命题。"""

BLIND_CASES = [
    {'name': 'blind_scaling_7sum', 'goal': 'x^2+y^2!=7*z^2', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'blind_scaling_5', 'goal': 'x^2!=5*y^2', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'blind_scaling_3y2', 'goal': 'x^2!=3*y^2', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'blind_descent_rename', 'goal': 'u^4+v^4!=w^2', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'blind_swapped_sides', 'goal': 'z^4!=x^4+y^4', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'blind_scaled_equation', 'goal': '2*x^4+2*y^4!=2*z^4', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'blind_mixed_unknown', 'goal': 'x^4+y^2!=z^4', 'given': '', 'domain': 'positive', 'expect': 'unknown'},
    {'name': 'blind_mixed_exists', 'goal': 'x^4+y^2!=z^2', 'given': '', 'domain': 'positive', 'expect': 'disproved'},
    {'name': 'blind_no_solution_9_unknown', 'goal': 'x^2+y^2!=9*z^2', 'given': '', 'domain': 'positive', 'expect': 'unknown'},
    {'name': 'blind_quartic_4y4_unknown', 'goal': 'x^4+4*y^4!=z^2', 'given': '', 'domain': 'positive', 'expect': 'unknown'},
    {'name': 'blind_false_pythagorean', 'goal': 'x^2!=y^2+z^2', 'given': '', 'domain': 'positive', 'expect': 'disproved'},
    {'name': 'blind_false_mixed', 'goal': 'x^2+3*y^2!=z^2', 'given': '', 'domain': 'positive', 'expect': 'disproved'},
]

MIGRATION_CASES = [
    {'name': 'rename_vars', 'goal': 'a^4+b^4!=c^4', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'swap_lhs_order', 'goal': 'y^4+x^4!=z^4', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'swap_sides', 'goal': 'z^4!=x^4+y^4', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'expanded_squares', 'goal': '(x^2)^2+(y^2)^2!=z^4', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'scaled_equation', 'goal': '2*x^4+2*y^4!=2*z^4', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'rename_rhs', 'goal': 'x^4+y^4!=w^4', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'direct_square', 'goal': 'a^4+b^4!=c^2', 'given': '', 'domain': 'positive', 'expect': 'proved'},
    {'name': 'scaling_renamed', 'goal': 'p^2+q^2!=3*r^2', 'given': '', 'domain': 'positive', 'expect': 'proved'},
]
