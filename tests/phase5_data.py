"""第五阶段验收题集：只给出原始命题与变量约束，不含任何证明路径。"""

CASES = [
    # 恒等式
    {'name': 'id_square', 'goal': '(a+b)^2=a^2+2*a*b+b^2', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'id_diff_squares', 'goal': '(a-b)*(a+b)=a^2-b^2', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'id_cube_sum', 'goal': 'a^3+b^3=(a+b)*(a^2-a*b+b^2)', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'id_three_vars', 'goal': '(a+b+c)^2=a^2+b^2+c^2+2*a*b+2*a*c+2*b*c', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'id_quartic_product', 'goal': '(x+1)*(x+2)*(x+3)=x^3+6*x^2+11*x+6', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'id_sos_expansion', 'goal': '(a-b)^2+(b-c)^2=a^2+2*b^2+c^2-2*a*b-2*b*c', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'id_cauchy', 'goal': '(a^2+b^2)*(c^2+d^2)=(a*c+b*d)^2+(a*d-b*c)^2', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'id_given_product', 'goal': 'x^2+y^2=58', 'given': 'x+y=10,x*y=21', 'domain': 'real', 'expect': 'proved'},
    {'name': 'id_with_linear_given', 'goal': 'a^2+2*a*b+b^2=1', 'given': 'a+b=1', 'domain': 'real', 'expect': 'proved'},
    # 第三阶段参数化事实（只给原始恒等式/命题）
    {'name': 'fact_norm_mult_even', 'goal': '(s*u-n*t*v)^2+n*(s*v+t*u)^2=(s^2+n*t^2)*(u^2+n*v^2)', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'fact_norm_mult_odd', 'goal': '(s*u-m*t*v)^2+(s*u-m*t*v)*(s*v+t*u+t*v)+m*(s*v+t*u+t*v)^2=(s^2+s*t+m*t^2)*(u^2+u*v+m*v^2)', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'fact_deep_hole_equidistant_e1', 'goal': 'm^2+m*(2*m-1)+m*(2*m-1)^2=(m-(4*m-1))^2+(m-(4*m-1))*(2*m-1)+m*(2*m-1)^2', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'fact_deep_hole_equidistant_e2', 'goal': 'm^2+m*(2*m-1)+m*(2*m-1)^2=m^2+m*(2*m-1-(4*m-1))+m*(2*m-1-(4*m-1))^2', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'fact_deep_hole_lower_bound', 'goal': 'a^2+a*b+m*b^2-a-m*b>=0', 'given': 'm>=1', 'domain': 'integer', 'expect': 'proved'},
    # 非负多项式（实数/非负）
    {'name': 'nn_amgm2', 'goal': 'a^2+b^2>=2*a*b', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_sum_squares', 'goal': 'a^2+b^2+c^2>=a*b+b*c+c*a', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_quad_form', 'goal': 'x^2+2*x*y+2*y^2+z^2>=0', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_pair_squares', 'goal': '2*a^2+2*b^2+2*c^2-2*a*b-2*b*c-2*c*a>=0', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_four_vars', 'goal': 'a^2+b^2+c^2+d^2>=a*b+c*d', 'given': 'a>=0,b>=0,c>=0,d>=0', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_schur3', 'goal': 'a*(a-b)*(a-c)+b*(b-a)*(b-c)+c*(c-a)*(c-b)>=0', 'given': 'a>=0,b>=0,c>=0', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_amgm3', 'goal': '(a+b+c)^3>=27*a*b*c', 'given': 'a>=0,b>=0,c>=0', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_amgm4', 'goal': '(a+b+c+d)^4>=256*a*b*c*d', 'given': 'a>=0,b>=0,c>=0,d>=0', 'domain': 'real', 'expect': 'proved', 'budget': 60},
    {'name': 'nn_cube_product', 'goal': 'x^3+y^3>=x*y*(x+y)', 'given': 'x>=0,y>=0', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_quartic_product', 'goal': 'x^4+y^4>=x^3*y+x*y^3', 'given': 'x>=0,y>=0', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_cyclic_quartic', 'goal': 'x^4+y^4+z^4>=x^3*y+y^3*z+z^3*x', 'given': 'x>=0,y>=0,z>=0', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_schur4', 'goal': 'a^4+b^4+c^4+a*b*c*(a+b+c)>=a^3*b+a^3*c+b^3*a+b^3*c+c^3*a+c^3*b', 'given': 'a>=0,b>=0,c>=0', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_product_amgm', 'goal': '(a+b)*(b+c)*(c+a)>=8*a*b*c', 'given': 'a>=0,b>=0,c>=0', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_vasc3', 'goal': '(a^2+b^2+c^2)^2>=3*(a^3*b+b^3*c+c^3*a)', 'given': '', 'domain': 'real', 'expect': 'unknown', 'budget': 20},
    {'name': 'nn_motzkin', 'goal': 'x^4*y^2+x^2*y^4+1>=3*x^2*y^2', 'given': '', 'domain': 'real', 'expect': 'unknown', 'budget': 15},
    # 等式约束下
    {'name': 'nn_zero_sum', 'goal': 'a^2+b^2+c^2>=a*b+b*c+c*a', 'given': 'a+b+c=0', 'domain': 'real', 'expect': 'proved'},
    {'name': 'nn_fixed_sum', 'goal': 'x^2+y^2>=50', 'given': 'x+y=10', 'domain': 'real', 'expect': 'proved'},
    # 整数命题
    {'name': 'int_nsq_ge_n', 'goal': 'n^2>=n', 'given': '', 'domain': 'integer', 'expect': 'proved'},
    {'name': 'int_consecutive_product', 'goal': 'n*(n+1)>=0', 'given': '', 'domain': 'integer', 'expect': 'proved'},
    {'name': 'int_divisible6', 'goal': '6 | n^3-n', 'given': '', 'domain': 'integer', 'expect': 'proved'},
    {'name': 'int_square_mod8', 'goal': '8 | (2*n+1)^2-1', 'given': '', 'domain': 'integer', 'expect': 'proved'},
    {'name': 'int_no_solution_mod3', 'goal': 'x^2+y^2!=3*z^2', 'given': '', 'domain': 'positive', 'expect': 'unknown'},
    # 参数命题
    {'name': 'par_square_shift', 'goal': '(x+t)^2>=0', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'par_quadratic', 'goal': 'x^2+2*t*x+t^2+1>=1', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'par_cauchy', 'goal': '(1+t^2)*2>=(1+t)^2', 'given': '', 'domain': 'real', 'expect': 'proved'},
    {'name': 'par_scaled_square', 'goal': '(a+b*t)^2>=0', 'given': '', 'domain': 'real', 'expect': 'proved'},
    # 错误命题（应给出反例）
    {'name': 'false_amgm_coeff', 'goal': 'a^2+b^2>=3*a*b', 'given': 'a>=0,b>=0', 'domain': 'real', 'expect': 'disproved'},
    {'name': 'false_square_coeff', 'goal': '(a+b)^2>=5*a*b', 'given': 'a>=0,b>=0', 'domain': 'real', 'expect': 'disproved'},
    {'name': 'false_integer_linear', 'goal': 'n^2>=2*n', 'given': '', 'domain': 'integer', 'expect': 'disproved'},
    {'name': 'false_real_square', 'goal': 'x^2>=2*x', 'given': '', 'domain': 'real', 'expect': 'disproved'},
]
