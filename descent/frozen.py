"""冻结版本记录（第十一阶段补充实验完成时首次冻结，11.5、11.6、11.7、19、20 重新冻结）。

1.8.1 重新冻结原因（在 1.8 登记之上合入 circuit 修复，保留既有登记）：
proofengine._circuit_on 残差更新由加 amount·m(a-b)^2 更正为减，使搜索残差
恒等于 effective-Σ amount·m(a-b)^2，与 proofcheck circuit 重放口径一致；
同文件既有协作截止检查一并冻结于新哈希。仅 proofengine.py 哈希与
KERNEL_VERSION 补丁号变更，其余 1.8 冻结文件、哈希与规则登记不变。

解冻（独立一元非负证书）：从 qspec_check 提取 qnonneg，纳入可信闭包。
qcheck 可对当前作用域中的整系数一元多项式直接重放已登记的两条 E1
规则。重算有限前缀和完整移位系数，整数域须覆盖正负半轴。历史表示图
及其代换仍须重放，实验开关只影响搜索。依据见 reports/default-search.md
及 tests/test_default_search.py。搜索模块和实验接线不进入可信闭包。

解冻（序覆盖 order_cover）：qcheck 新增 E1 叶子规则 order_cover，
证书仅含 rule；核验端从当前目标 Or 的 2 或 3 个 Atom 叶重算：各叶
须为同一非零多项式 P 的非零有理倍（方向按倍数翻转符号集）、关系
只取 =/>=/> 且无模数、变量在作用域内，符号并集恰覆盖正/零/负
（严格互补二分、标准三分及重叠叶均可，只证覆盖不宣称互斥）。
数学根据为有序环全序三歧性，与既有 case_split/order_cases 同级。
其余分支证明沿用 or_elim/atom/exists_intro 等既有规则。本次仅
qcheck.py 与 whitelist.py 变更并同步其哈希，KERNEL_VERSION 升至
nt-kernel/quantified-1.8；依据见 reports/direction-splits.md 与
tests/test_qsplit*.py。搜索侧 qsplit/qsearch 分裂提议不入可信闭包。

解冻（量化反例树证书）：qcheck 的 counterexample 证书新增可选 tree
字段（与 legacy env-only 证书并存且严格分派）：env 须恰等于给定
参数集（单层显式 ∀ 变量或隐式自由变量与 given 自由变量之并），不含
内层绑定变量；given 须无量词且地面为真；否证对象由原题确定性代入
构造（不采信证书自报公式），tree 以原有规则证明该实例的否定，
仍经同一 _Verifier 重放（含 descent_rules/qrep 消融开关）。不新增
规则：模穷尽用既有 residue_clash、符号矛盾用既有 atom 组合证据，
骨架为既有 not_intro/exists_elim。本次仅 qcheck.py 变更（搜索侧
qsearch.py 不在可信闭包），旧 env 证书与第10题证书不变。依据与复测
见 reports/quantified-refutations.md 与 tests/test_qrefute.py。

解冻（可变宽度区间分类）：qcheck 新增 interval_induction 规则，核验实现为
新模块 qinterval_check.py（纳入 KERNEL_FILES），与 difference_induction
共用 qinvariant.verify_family 的差分轨道核验；whitelist 同步登记 E2。
解冻理由见 reports/witness-invariants.md；
依据见 qinterval_check.py 模块 docstring 与 tests/test_qinterval.py。
独立核验只重放区间分类证书：P(0)=l 且 ΔP>=1 保证区间首尾相接全覆盖，
左、右端点族逐项核验后由原子对 n 至多一次的仿射性质推出区间内成立，
不作有限抽样外推。

解冻（通用赋值实例化 qspec）：qcheck 新增 qspec_goal 透明容器规则（与
qrep_goal 同受 qrep 消融开关控制），核验实现为新模块 qspec_check.py
（纳入 KERNEL_FILES）；whitelist 同步登记 qspec_goal（E2 容器）与
poly_nonneg_nat/poly_nonneg_int（E1）。规则为全称实例化 + 域包含 +
等式替换：已核验基引理 ∀t∈N ∃w Q(w)=t（自然域 all_rep_nat、整数域
all_rep_int，均经 qrep_check 完整重放）实例化 t:=P(n)，前提为整系数
一元多项式 P 在该域上非负且为整数（整数域须负半轴代入 P(-m) 同法
覆盖；positive 见证域拒绝）。非负证书由有限精确前缀 + 移位二项式展开
尾部全非负系数重放，不作有限抽样外推。老 qrep_goal 证书不变、
原第10题仍以相同证书重放。解冻理由与复测见 reports/form-specialize.md；
依据见 qspec_check.py 模块 docstring、tests/test_qspecialize*.py。
搜索模块 qspec_search 不入可信闭包。

解冻（表示事实图 qrep）：qcheck 新增 qrep_goal 透明容器规则，核验实现
qrep_check.py 逐节点分派至 qcompose_check/qcollision_check/qbalance_check
三叶独立核验器（四文件纳入 KERNEL_FILES）；whitelist 逐图节点规则登记
依据与适用条件（compose_fact/collision_fact/balance_fact/mul_closed/
div_quotient/k_not_dvd_prime/strict_descent/prime_rep/all_rep_int/
const_rep/zero_rep/sign_return/embed_*），容器本身不新增推理。适配层
仅在顶层传入当前 wrapped 原 AST、given 列表（list）与 domain，强制
verify_goal 的整题 all_rep_nat 请求与自然数域，不信任 cert 内嵌自报；
qrep 消融开关与 descent_rules 严格独立。解冻理由与复测见
reports/form-kernel.md；依据见 qrep_check.py 模块 docstring 与
tests/test_qrep_kernel.py。搜索快照 qrep_search/qcompose_search/
qcollision_search/qbalance_search 不入可信闭包。

解冻（辅助差分不变量）：qcheck 新增 difference_induction 规则，核验实现在
新模块 qinvariant.py（纳入 KERNEL_FILES）；whitelist 同步登记 E2。
解冻理由见 reports/witness-invariants.md；
依据见 qinvariant.py 模块 docstring 与 tests/test_qinvariant.py。
独立核验只重放差分轨道证书：带余除法分类全覆盖、等式系数恒等判定、
平移二项式基非负证明，不读取/导入搜索模块，不作有限抽样外推。

解冻（通用递归见证）：qcheck 新增 recursive_witness 规则，核验实现在
新模块 qrecurrence.py（纳入 KERNEL_FILES）；whitelist 同步登记 E2。
解冻理由与复测见 reports/recursive-witnesses.md；
依据见 qrecurrence.py 模块 docstring 与 tests/test_qrecurrence.py。
核验器与搜索端完全独立：基例精确代入，步步用不依赖样本的仿射矩阵
恒等式/非负组合重放，不比对任何固定递推答案。单纯形与 qlinear.solve
只作候选提议：LP 最优时从基变量抽点并用原始行列直接验证，等式系数
按原多项式独立复算比对后才接受（qlinear.py 纳入 KERNEL_FILES）。

解冻（通用整数构造）：qcheck 新增 divides_elim（整除定义提取商）与
euclid_facts（带余除法+第二分量良序归纳引入任意整数对行约化事实的
续延规则）两条 E2 规则，核验实现在新模块 qeuclid.py（纳入
KERNEL_FILES）；whitelist 同步登记。解冻理由与复测见
reports/integer-witnesses.md；依据见 qeuclid.py
模块 docstring 与 tests/test_qeuclid_witness.py。qeuclid 核验器
与生成侧完全独立：基例仅整常数代表元等式，归纳步用独立形式
变量核验回代恒等式，不调用生成常量表。

多项式欧几里得约化新增符号同余与 gcd 等式，收紧整系数与赋值核验，
规划器跟踪新增多项式字段。解冻依据与复测见 reports/poly-euclid.md。

阶段 21 纳入跨核分支证据、范数与分配、半和差、规划器作用域核验。见 reports/phase21.md。

阶段 20 更新数论谓词、余数、乘积序、参数序、平方和障碍及良序核验。
规划器向最小性核验传递共同缩放等式。接口不变，依据见 reports/phase20.md。

阶段 19 重新冻结原因：整数见证域与作用域收紧，递降子证明执行调用方白名单，
新增量词、幂见证和素指数证明核验。只冻结核验依赖，不把候选枚举加入可信边界。
依据与复现见 reports/phase19.md。规划器和会话接口版本不变。
11.7 重新冻结原因（保留变更理由）：独立复现两组通用健全性问题及
11.7 replay 变异修复——statement 仿射登记严格结构（x^2+x 非仿射）
与原始定义域保留（约分/嵌套/前提分式分母非零条件、有限和嵌套分式
拒绝）、proofcheck residue_divide 绑定原题除数并核实际剩余类、
case_split 按 (split,pattern) 精确重建新变量域、eliminate 收紧为
原始等式非零常数倍 (var-expr) 的唯一标量恒等判据、order_cases
间隙新鲜性、乘子空变量/指数类型、circuit 因子 m 非负、wamgm
权重计数、lemma 类型限制；proofengine residue_divide 变量域补
posint 并剔除非整数域、circuit 搜索按相同条件过滤并合并公共因子。
平移和分类共用单变量新鲜性检查。gdcheck 要求同一最小解的所有
递降叶共用度量，对称交换必须保持该度量。
11.6 重新冻结原因（保留变更理由）：独立审查 8 项测试修复——
通分分母符号不变性（statement）、descent 正整数域门禁与零整体
因子拒绝（proofcheck）、case_false 空划分拒绝（ntcheck）、
case_split 分支域来源限制（proofcheck）、和度量全部分量链
核查（gdcheck）、verify_tree 上下文新增事实合法引入绑定。
gdcheck.py 自本次起纳入冻结范围。
11.5 重新冻结原因：数学核验器健全性专项修复——域交集语义、
反例域检查、NT 子证书绑定、verify_tree 重构、最小性规则
正整数域、白名单 F1-F17 审计修复、跨策略缓存隔离、会话
累计预算单调。接口版本 1.0 -> 1.1（累计预算与硬截止语义）。
任何后续修改都必须同步更新此处哈希并在报告中记录理由（即解冻）；
tests/test_frozen.py 核对当前文件与此处记录一致。
"""
import hashlib
import os

INTERFACE_VERSION = 'planner-session/1.1'
KERNEL_VERSION = 'nt-kernel/quantified-1.8.1'
PLANNER_VERSION = 'proofplan/poly-euclid-1.0'
KERNEL_FILES = [
    'descent/qshift_bridge.py',
    'descent/branches.py',
    'descent/rules.py',
    'descent/qhalf.py',
    'descent/ntresidue.py',
    'descent/normring.py',
    'descent/logic.py',
    'descent/kernel_route.py',
    'descent/forms.py',
    'descent/facts.py',
    'descent/distribution.py',
    'descent/check.py',
    'descent/binary.py',
    'descent/algebra.py',
    'descent/ntkernel.py',
    'descent/ntcheck.py',
    'descent/bidir.py',
    'descent/whitelist.py',
    'descent/proofcheck.py',
    'descent/proofengine.py',
    'descent/statement.py',
    'descent/gdcheck.py',
    'descent/qformula.py',
    'descent/qcheck.py',
    'descent/qeuclid.py',
    'descent/qlinear.py',
    'descent/qrecurrence.py',
    'descent/qinvariant.py',
    'descent/qinterval_check.py',
    'descent/qroots.py',
    'descent/qresidue.py',
    'descent/qorder.py',
    'descent/qshift.py',
    'descent/qdescent.py',
    'descent/power_check.py',
    'descent/valuation_proof.py',
    'descent/qcompose_check.py',
    'descent/qcollision_check.py',
    'descent/qbalance_check.py',
    'descent/qrep_check.py',
    'descent/qspec_check.py',
    'descent/qnonneg.py',
]
PLANNER_FILES = ['descent/proofplan.py', 'descent/planner_interface.py']
KERNEL_HASHES = {
    'descent/qshift_bridge.py': '131f496af0226f9b33caddafa9fdbc6656d5ba039a3986ffc0eedaff6e604e2a',
    'descent/branches.py': '23ff03e6d5e1ce36857aa353f39ed9ad857fa01a0a01d7cc73a5af9253c129b1',
    'descent/rules.py': '17cb7a11ebe656922317050e2ab7d38f3adc3fefaa355628dafe761a5c3a0da9',
    'descent/qhalf.py': 'b9397f6cb759c2200a8d4d8dc5f35f702b86265bb88aa6b698c322b84f7abc9e',
    'descent/ntresidue.py': '9fb4527d7805e2c60c7ae36c11ab69fce7c9ae4b2390a1d1023c8b1daee86a80',
    'descent/normring.py': '15c28446d8d70aae278eed0a470893311c29aa3facd5e973b342ea6fb4edef10',
    'descent/logic.py': '69cd9b2f3d17ec2ae08798b2be62b330fbae3406e07a3bc0ba8670772542153f',
    'descent/kernel_route.py': 'dc4058c0d45a80b6b01e727b832432c90444b889d249757e34dead4c5c116ed1',
    'descent/forms.py': 'b15b5772bd82fa4375eecf0903ba399421012c72203680eccf7369fcb57b7d6f',
    'descent/facts.py': '7ed867e337628c4a57246d8d12e0ca3b2bcbf72e043407a2addf91aa600462a0',
    'descent/distribution.py': '9d9b9a80d1e0831a6e69b475504a6ed5c11a457c5b1920511cbc9e1c28f9c222',
    'descent/check.py': '053c1bf957fe941fe28cd69e6b9d34e0e19af1fa2941489709d3546fc5732fa7',
    'descent/binary.py': '3960865db648942b7e2464f015cc502b0abad8e00d9a823bf01dd636e8e4d95a',
    'descent/algebra.py': '040813800d414477a56acf9bf71c4f9812f56a36583c6eb88eeedc9f3279b8d6',
    'descent/qresidue.py': 'de285d5988c24f72cc55c8b8b57cd7c1a45610efb3c11aa7e5918e4b92de12dd',
    'descent/qorder.py': 'd3ca515d568b5e2d46858281cb36937cd3ffa08230d4b9d6e701f70bbf0fcd44',
    'descent/qshift.py': 'c232f20b8f36f8bdb92d46300634a7b5e238683f1645b2bcfd236c63f81edaa3',
    'descent/qdescent.py': 'bc07e778e787b36f9564d438be1852671881e8bc28b1ad3b57406a084eba6410',
    'descent/ntkernel.py': '04ed95e09e954e0904fb2c917ff56c64f6619324510abcd8e1563e0477cd8366',
    'descent/ntcheck.py': '149fc7219af6d477d1516aeab14cef2b2b19ee016644a8bc8ae42fe6c913d90e',
    'descent/bidir.py': '77489b8fd9e1ca96ecdd454582ae79617ef48ddb3eba646948474b1ca969ade2',
    'descent/whitelist.py': 'a43253040ef7acbead0a28476a883facbc8747bfa0688dc5181a6e9ab35cb447',
    'descent/proofcheck.py': 'b662903a86d3f1cbb3ad516a73bf359d5341e465c63f72feee94f2bea3e52bf9',
    'descent/proofengine.py': '1053d8227101a7b52ff21f9df064570cb6816dd19868dd3516b07c53178e2234',
    'descent/statement.py': '066d9bcc12ce9383f4f107f9ba580f9d0a514b3c3dfc23f63da87da4af2aea07',
    'descent/gdcheck.py': '6592c800f4b2e91a1755db8b33431f5f960ac46977238bd32f96d7068889cba3',
    'descent/qformula.py': 'a719b343ce827ac44dfe7ce0e1c9c4e7c1539d8addaffd6d55f7df8ae3d2ec7d',
    'descent/qcheck.py': 'e46373a81e74fc69245c7215ed80147b292c40d9561dc983dfafdce41fcaffb8',
    'descent/qeuclid.py': 'd20885a57612ef48fe5e0bd8256c54eda67f980b07915db52d08b5e18fced9c4',
    'descent/qlinear.py': 'eb1a99eaedf9e7bc8027ec608e7ecc74734ca4f8d3ee03a4d5fa1d6e3fc2125c',
    'descent/qrecurrence.py': 'a8b1b340be3d2b0d5fb061186d28c9a2fc5dff46127231c96cc7bfe176c55dd3',
    'descent/qinvariant.py': 'f9edc36f0469f3ad2ccb03d3eb111f5d1c64194a00e1bab6a0ee3dac94fbb1c5',
    'descent/qinterval_check.py': 'c65a3781bf8501e381634a32a9658e5c90406954f7354ffbf1260cbcda8bf5b5',
    'descent/qroots.py': '9b94d6c839a1bb6691aeb5f076679dcdbbcfb7d1eba711465190783a3901b43a',
    'descent/power_check.py': '7cf2764592c19ec5b2087a26f094e5c4d32d6e6b164e703f901055ffb2a031cd',
    'descent/valuation_proof.py': 'ad578a93febc0deba6c4c7917e7b6dfb50afb894f684b06061370a4da21fa04d',
    'descent/qcompose_check.py': '36913f2bc1158ba7451b4801a0ddf0e92fcd3c151e07e3ac661bcddba16853d2',
    'descent/qcollision_check.py': 'fa00d7f82de4c20983f028b51ac19d6fa576b7bcd6d3cdc90864046b06b0ef15',
    'descent/qbalance_check.py': '1ea516259a5ea488672c28a4352676759c50d899b1fb57f07ac27f2977580552',
    'descent/qrep_check.py': '3374a2c25a53e2575b5e136c63fd6e851a2ca3ba2752664986643f2c15c031fb',
    'descent/qspec_check.py': '82e6e36335dec1f2ed43db8da4f1f49a17f0dc24db60b56b74c9a2bc671425b9',
    'descent/qnonneg.py': 'b0c5c09af68b83bd161967c49fd0e71562d20ab6f3401c3d80637d1b41bab0f2',
}
PLANNER_HASHES = {
    'descent/proofplan.py': '84b2d8fd375071f9b137f4f37772de165fb4338aa28dea73a688999a11ecac7b',
    'descent/planner_interface.py': 'de1e0b7e659de8ef37fc358f2757ca2d8037a4c66290859a708d411cfb0026cc',
}

def verify_frozen(root="."):
    """返回与冻结哈希不一致的文件列表（空 = 一致）。"""
    bad = []
    for rel, expected in {**KERNEL_HASHES, **PLANNER_HASHES}.items():
        path = os.path.join(root, rel)
        with open(path, "rb") as source:
            actual = hashlib.sha256(source.read()).hexdigest()
        if actual != expected:
            bad.append(rel)
    return bad
