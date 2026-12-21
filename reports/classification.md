# 第三阶段：范数欧几里得环的一般分类

## 0. 范围与记号

环结构指 $\mathbb Z^2$ 格点环，满足：

- (H1) $Q(x,y)=Ax^2+Bxy+Cy^2$ 为正定整系数二元二次型；
- (H2) 格上双线性乘法封闭、交换、结合，有整数单位元 $u$；
- (H3) 共轭 $J$ 为 $\mathbb Q$-线性对合，$J(u)=u$，且 $xJ(x)=Q(x)u$；
- (H4) 范数可乘：$Q(x*y)=Q(x)Q(y)$。

记 $M(Q)=\sup_{x\in\mathbb R^2}\inf_{z\in\mathbb Z^2}Q(x-z)$
（覆盖半径平方）。约定：结构范数欧几里得，是指对一切
$x,y\ne0$ 存在整数商 $q$ 使余数 $r=x-q*y$ 满足 $Q(r)<Q(y)$。
(H3)(H4) 下取 $t=xJ(y)/Q(y)\in\mathbb Q^2$，则 $x=t*y$
（在 $\mathbb Q\otimes$ 代数中），且 $Q(r)=Q(y)Q(t-q)$；
反之任一有理点 $t$ 可取分母倍数写成两个格点元素之商。
故范数欧几里得 $\iff$ 每个有理点 $t$ 都有格点 $q$ 使
$Q(t-q)<1$ $\iff M(Q)<1$。

## 1. 约化完备性：单位元基与两族标准形式

**引理 1** $Q(u)=1$ 且 $u$ 本原。
对任意非零 $w$，由 (H2)(H4) 与 $u*w=w$ 得 $Q(u)Q(w)=Q(w)$，
故 $Q(u)=1$。若 $u=dw$（$d>1$ 整数），则 $1=d^2Q(w)$，
而 $Q(w)$ 为正整数，矛盾。故 $u$ 可扩充为 $\mathbb Z$-基
$(u,v)$（本原向量扩基是初等数论的 Bézout 定理，列入人工定理）。

记 $\langle x,y\rangle=(Q(x+y)-Q(x)-Q(y))/2$。
由 $(x+y)J(x+y)=Q(x+y)u$ 展开得恒等式
$xJ(y)+yJ(x)=2\langle x,y\rangle u$（对 $x=u$ 给出
$J(v)+v=2\langle u,v\rangle u$）。

写 $v^2=\alpha u+\beta v$（$\alpha,\beta\in\mathbb Z$，基表示唯一）。
由 $vJ(v)=Q(v)u$ 与 $J(v)=\beta u-v$ 得
$\beta v-v^2=Q(v)u$，即
$$v^2=-mu+bv,\qquad b:=\beta=2\langle u,v\rangle,\quad m:=Q(v)\in\mathbb Z_{\ge1}.$$
于是 $Q(su+tv)=s^2+bst+mt^2$，乘法由 $u$ 为单位元与上式决定，
两个坐标式为 $(ss'-mtt',\ st'+ts'+btt')$。判别式 $b^2-4m$ 是
$Q$ 的判别式（基变换下不变）。

换基 $v\mapsto v+ku$（$k\in\mathbb Z$）给出
$b\mapsto b+2k$，$m\mapsto m+bk+k^2$（用
$\langle u,v+ku\rangle=\langle u,v\rangle+k$，$Q(u)=1$）。
取 $k=-\lfloor b/2\rfloor$ 可使 $b\in\{0,1\}$，且此归一化唯一。
因此每个满足 (H1)–(H4) 的结构，在整数基变换下恰是以下两族之一：

- **偶族** $E_n$：$b=0$，$Q(s,t)=s^2+nt^2$，$n=m\ge1$，判别式 $-4n$；
- **奇族** $O_m$：$b=1$，$Q(s,t)=s^2+st+mt^2$，$m\ge1$，判别式 $-(4m-1)$。

反之两族满足 (H1)–(H4)：代入恒等式由
`descent/familycheck.py` 以带参数的多项式恒等式验证
（范数可乘、共轭 $E_n:(s,t)\mapsto(s,-t)$、
$O_m:(s,t)\mapsto(s+t,-t)$ 使 $xJ(x)=Q(x)u$），结合交换性由
以 $v^2=-mu+bv$ 为关系的多项式商环构造得到（只含 $u,v$ 的
三元结合律逐项归约到同一多项式，属直接展开）。约化完备：
任意满足假设的结构都落入两族之一。

## 2. 偶族的精确公式

$Q(s,t)=s^2+nt^2$ 可分离。对任意 $(x,y)$ 分别取最近整数坐标，
得 $\inf_z Q\le\frac14+\frac n4$；点 $(\frac12,\frac12)$ 处每坐标
距最近整数恰 $\frac12$，故 $\inf_z Q= \frac{1+n}{4}$。于是
$$M(E_n)=\frac{n+1}{4}\quad(n\ge1),\qquad M<1\iff n\in\{1,2\}.$$
$n=3$ 时 $M=1$，点 $(\frac12,\frac12)$ 给出否定证书（下界精确）。

## 3. 奇族的精确公式

记 $Q(s,t)=s^2+st+mt^2$，基向量 $e_1,e_2$（坐标单位元）。

**下界。** 点 $(\frac12,\frac12)$ 处：完成平方
$Q(x,y)=(x+\frac y2)^2+(m-\frac14)y^2$。对格点偏移
$X,Y\in\{\dots,-\frac12,\frac12,\dots\}$，
$|Y|=\frac12$ 时最小值在 $(X,Y)=(\frac12,-\frac12)$ 或
$(-\frac12,\frac12)$ 取到 $m/4$；$|Y|\ge\frac32$ 时
$Q\ge(m-\frac14)\cdot\frac94>m/4$。故该点处 $\inf=m/4$，即
$M(O_m)\ge m/4$，$m\ge4$ 时 $M\ge1$，一次排除无穷多个。

**深洞点。** 令 $P=\left(\frac{m}{4m-1},\frac{2m-1}{4m-1}\right)$。
它与 $0,e_1,e_2$ 等距（即 $\langle P,e_i\rangle=Q(e_i)/2$），
且 $Q(P)=m^2/(4m-1)$。这两条是有理函数恒等式：
$(4m-1)^2Q(P)$ 与 $(4m-1)^2$ 乘各距离平方展开后均为
$m$ 的多项式且逐项相等，由 `familycheck` 的
`odd_circumcentre` 项对一切 $m$ 验证。
下界：对任意格点 $z=(a,b)$，
$Q(P-z)=Q(P)-2\langle P,z\rangle+Q(z)$，
而 $2\langle P,z\rangle=a+mb$，且多项式恒等式（`odd_lower_identity`）
$$Q(a,b)-a-mb=\Big(a+\frac{b-1}{2}\Big)^2+\frac{(b-1)\big((4m-1)b+1\big)}{4}$$
右端按 $b\ge1$、$b=0$、$b\le-1$ 三种情形分别非负
（$b=0$ 时平方项 $\ge\frac14$ 抵消第二项的 $-\frac14$）。
故 $\inf_z Q(P-z)=m^2/(4m-1)$，即 $M(O_m)\ge m^2/(4m-1)$。

**上界。** 基本平行四边形 $(0,e_1,e_2,e_1+e_2)$ 沿对角线分为两个
全等三角形 $T_1=(0,e_1,e_2)$ 与 $T_2=(e_1,e_2,e_1+e_2)$
（后者由绕 $(e_1+e_2)/2$ 的中心对称得到，圆心为 $e_1+e_2-P$）。
$P$ 在 $T_1$ 内部（坐标均在 $(0,1)$ 且和 $<1$）。
把 $T_1$ 以 $P$ 为中心连接顶点与边中点分成 6 个小三角形；
每小三角形指定其直角顶点 $A$，$Q(\cdot-A)$ 在小三角形上的最大
值由凸性在顶点取得：圆心处为 $m^2/(4m-1)$，顶点处为 0，
边中点处为边长的平方除以 4，而三边平方为 $1,m,m$，
$m/4\le m^2/(4m-1)$（差为 $m/(4(4m-1))>0$）。故平行四边形内
每点都距某格点 $\le m^2/(4m-1)$，即 $M(O_m)\le m^2/(4m-1)$。

综上
$$M(O_m)=\frac{m^2}{4m-1}\quad(m\ge1),\qquad
M<1\iff m^2-4m+1<0\iff m\in\{1,2,3\}.$$

**统一排除界。** 两族合起来，点 $(\frac12,\frac12)$ 给出
$M(Q)\ge(|d|+1)/16$（$d$ 为判别式：偶族甚至有精确值
$(|d|+4)/16$）。$|d|>15$ 时右端 $\ge1$，一次排除无限多个候选；
$|d|=15$（奇族 $m=4$）由精确公式 $16/15>1$ 排除。

## 4. 分类定理

**定理。** 在假设 (H1)–(H4) 内，结构范数欧几里得当且仅当其标准形式为
$E_1,E_2,O_1,O_2,O_3$ 之一，即判别式属于 $\{-4,-8,-3,-7,-11\}$。

证明：约化（§1）把任意结构化为两族；精确公式（§2、§3）给出
$M<1$ 的参数范围；由 §0 的等价刻画得结论。边界情形 $E_3$
（判别式 $-12$，$M=1$）由点 $(\frac12,\frac12)$ 直接否定，
不依赖上确界可达性。

## 5. 有限剩余实例与机器证书

无穷分类在 §3 的下界之后只剩偶族 $n\le3$、奇族 $m\le3$ 加边界
奇族 $m=4$ 待定参数（由精确公式一并处理）。第二阶段的独立证书
（`results/euclid-classification.json`，核验器
`discocheck.verify_euclidean_certificate`）逐个覆盖这些代表元
（证书中奇族取 $B=-1$ 的符号等价代表，与标准形 $B=+1$ 由
$t\mapsto -t$ 互搬，核验器对两种符号都直接算出同样的 $M$）：

| 标准形式 | 判别式 | $M$ 精确值 | 证书状态 |
|---|---:|---:|---|
| $E_1$ | -4 | $1/2$ | PROVED（grid 覆盖） |
| $E_2$ | -8 | $3/4$ | PROVED |
| $E_3$ | -12 | $1$ | DISPROVED（边界点） |
| $O_1$ | -3 | $1/3$ | PROVED |
| $O_2$ | -7 | $4/7$ | PROVED |
| $O_3$ | -11 | $9/11$ | PROVED |

参数族层面的代数事实（两族的范数恒等式、共轭、奇族圆心等距与
中心值、下界分解恒等式、半点值）由 `descent/familycheck.py`
以含参数变量的多项式恒等式一次验证，结论对一切参数成立，
不是有限枚举。

## 6. 信任边界

- **机器发现的规律**（作为发现线索，不作为证明步骤）：有限实例的
  $M$ 值表（$1/3,1/2,4/7,3/4,9/11$ 及辅助计算中
  $m,n\le12$ 的 Voronoi 精确值）提示了偶族分离公式与奇族
  $m^2/(4m-1)$ 的猜想；猜想随后由 §2、§3 的一般证明取代。
- **人工提供的定理**：本原向量可扩基（Bézout）、凸函数在多边形
  上最大值在顶点取得、完成平方的符号讨论、§0 的
  “除法存在性 $\iff$ 覆盖”在 (H3)(H4) 下的直接推导。
  这些都在本文中写明了使用位置；核验器只做精确有理算术复核，
  不信任搜索器的状态判断。
- **未经证明的假设**：在假设 (H1)–(H4) 之内没有剩余假设。
  (H1)–(H4) 本身是范围声明，不是结论：不满足共轭或结合性的
  双线性律（第一阶段发现的大量扭曲结构）不在本定理范围内，
  定理也不声称对任意正定二次型（无环结构时）成立。

## 复现

```sh
python3 -m descent.familycheck
python3 -m descent.euclid --input results/discovery-phase1-expanded.json --out results/euclid-classification.json
python3 -m unittest tests.test_discovery tests.test_euclid tests.test_familycheck -v
```