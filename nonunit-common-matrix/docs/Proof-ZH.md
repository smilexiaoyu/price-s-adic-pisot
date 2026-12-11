# 非幺模共同矩阵型 S-adic Pisot 系统的纯离散谱

## 1  非幺模共同矩阵型 S-adic Pisot 系统的纯离散谱

### 定理及其量词

设 $A=\{0,\ldots,d-1\}$，其中 $d\geq 1$。给定任意无限序列 $\sigma=(\sigma_t)_{t\geq 0}$，每个代换把字母送到有限字，并按拼接延拓。设所有代换都有同一个关联矩阵 $M$。这里列标代表被替换的字母，行标代表输出字母。

$$
M_{ij}=|\sigma_t(j)|_i \qquad (i,j\in A,\ t\geq 0).
$$

假定 $M$ 本原，即某个正整数次幂逐项严格为正。假定特征多项式在 $\mathbb{Q}$ 上不可约，有实根 $\beta>1$，其余复根的模均小于一。本题的非幺模情形要求 $|\det M|>1$。

记 $B(s,m)=\sigma_s\circ\cdots\circ\sigma_{s+m-1}$，零次积为恒等。语言由所有 $B(0,m)(i)$ 的有限因子组成。以每个有限窗口皆属于此语言为条件，分别得到双向空间 $X$ 与单向空间 $X^+$，移位都记为 $T$。

### 结论

对每条这样的指令序列，两个移位各自都有唯一不变概率测度 $\mu$。对各自的复 Hilbert 空间，令 $U g=g\circ T$，则

$$
\overline{\mathrm{span}_{\mathbb{C}}\{g\in L^2(\mu):\ \exists\,\lambda\in\mathbb{C},\ Ug=\lambda g\}}=L^2(\mu).
$$

指令的顺序完全任意。证明不假设指令回归，也不预设平衡性、几何重合或某个不变测度。

`Nonunit.PureDiscreteConjecture  /  Nonunit/Target.lean`

`Nonunit.pureDiscreteConjecture  /  Nonunit/Complete.lean`

### 更强的直接表述

固定矩阵的列和固定了每个代换字的长度，因而实际出现的代换只有有限种。不可约性与扩张根还推出行列式非零。直接入口去掉了对行列式的限制，同时覆盖幺模情形。

`Nonunit.all_directives  /  Nonunit/Directive.lean`

## 2  同一个矩阵给出所有层级的统一估计

以下重点讨论 $d\geq 2$。每个层级的语言用同样的方法定义，把起始层从零改为 $s$ 即可。

### 从代换字到两种长度

记 $P(u)\in\mathbb{Z}^d$ 为各字母在 $u$ 中的计数列向量，$S(z)=\sum_i z_i$。符号长度为 $|u|=S(P(u))$。每个长度为 $m$ 的代换积都满足

$$
P(B(s,m)(u))=M^m P(u).
$$

取左右特征向量 $\ell$ 和 $f$，使 $\ell_i>0$，$\ell M=\beta\ell$，$Mf=\beta f$，$S(f)=1$。把每个字母看成长度为 $\ell_i$ 的半开区间。写

$$
H(z)=\ell z,\quad L=\sum_i\ell_i,\quad \rho=H(f),\quad \pi z=z-S(z)f.
$$

几何长度为 $H(P(u))$，经 $m$ 次代换恰好放大 $\beta^m$ 倍。投影 $\pi$ 消去了唯一的扩张方向。

### 统一偏差

特征多项式在有理数域上不可约，因而可分。展开到复特征基后，$\pi M^m e_j$ 的每个坐标都是收缩根幂的有限线性组合，绝对值可求和。

把一个合法因子逐层向上分解。每步只有两端可能切到不完整的代换字，每端的贡献由有限规则集统一控制。各层投影误差求和，得到一个与指令和起始层无关的 $D\geq0$，对每个合法因子均有

$$
\|\pi P(u)\|_\infty\leq D,\qquad |H(P(u))-\rho |u||\leq LD.
$$

应用于完整代换字，几何长度 $\beta^m\ell_i$ 可任意大，故 $\rho>0$。本原性又保证任一合法字在足够高的每个代换字内出现。字母数至少为二时，字长一致趋于无穷，双向空间非空且极小。单字母情形由增长直接得到单点空间。

`Nonunit.DataOK.summable_columns  /  Nonunit.DataOK.uniform_discrepancy`

`Nonunit.Model.error  /  Nonunit.Model.rho_pos  /  Nonunit.unary`

## 3  把无限多种顺序归约为有限张重合表

几何区间有交集只是起点。我们要找同一个字母，并且要求它在两条代换字中的位置满足一个整数向量等式。这个等式稍后将给出精确的符号距离。

### 位移与重合

状态 $(i,j,z)$ 记录两个字母及整数位移 $z$。当 $[0,\ell_i)$ 与 $[H(z),H(z)+\ell_j)$ 相交时，称它有正重叠。对关联矩阵为 $M_\tau$ 的代换 $\tau$，若存在切分

$$
\tau(i)=xar,\qquad \tau(j)=yat,\qquad P(x)=M_\tau z+P(y),
$$

就记 $\mathrm{Hit}_\tau(i,j,z)$ 为真。若先按 $\tau$ 切出 $xar$ 和 $ybt$，子状态为 $(a,b,M_\tau z+P(y)-P(x))$。按拼接展开，复合 $\alpha\circ\tau$ 命中父状态，当且仅当某次切分的子状态被 $\alpha$ 命中。子状态正重叠蕴含父状态正重叠。

### 有限性与统一界

只考虑以下集合内的位移。由 $\rho S(z)=H(z)-\ell\pi z$ 知，所有坐标都受界，故此集合有限。

$$
K=\{z\in\mathbb{Z}^d: |H(z)|\leq L,\ \|\pi z\|_\infty\leq 1+2D\}.
$$

选 $q\geq1$ 使 $m\geq q$ 时对 $z\in K$ 一致有 $\|\pi M^m z\|_\infty\leq1$。两段前缀各贡献至多 $D$。因此长度至少为 $q$ 的代换积产生的正重叠子状态仍落在表内。

固定起始层 $s$，给每个 $p=0,q,2q,\ldots$ 写下 $B(s,p)$ 在 $A^2\times K$ 上的命中真值表。表的种数至多 $r=2^{d^2|K|}$。前 $r+1$ 张中有两张相同，记其位置为 $p,p+m$，其中 $m\geq q$。

下一步证明，较早的表已经命中全部正重叠。于是可取统一上界 $N=rq$。它与指令和起始层无关，实际选出的 $p$ 可以随二者而变。

`Nonunit.meet_map  /  Nonunit.Model.finite_pool  /  Nonunit.Model.control`

`Nonunit.Model.pool_child  /  Nonunit.Model.uniform`

## 4  为什么两张相同的表就足够

### 固定一段，调用单代换定理

取两张相同的表之间的代换积 $\tau=B(s+p,m)$。它的关联矩阵是 $M^m$，仍本原。扩张根 $\beta^m$ 的次数不变，原因是固定 $\beta^m$ 的域嵌入只能把 $\beta$ 送到模大于一的共轭根，而这样的根只有 $\beta$。因此

$$
\mathbb{Q}(\beta^m)=\mathbb{Q}(\beta),\qquad [\mathbb{Q}(\beta^m):\mathbb{Q}]=d.
$$

由谱映射定理，其余根依然收缩。这就核实了单代换重合定理所需的不可约 Pisot 条件，且 $\ell$ 仍是正左特征向量。对每个正重叠，该定理给出某个 $h\geq0$ 使 $\tau^h$ 命中它。此处使用的单代换定理有完整 Lean 源码，随本项目一起编译。

`PaperLib.Pisot.Native.exists_common_descendant_of_overlap`

`Nonunit.pisot_power  /  Nonunit.Model.periodic`

### 把命中拉回较早的表

对 $h$ 归纳证明，表内任何被 $\tau^h$ 命中的状态均被 $B(s,p)$ 命中。零次幂命中只可能是同一字母、零位移。非空代换字立即给出所需重合。

设 $\tau^{h+1}$ 命中某状态。先切开一次 $\tau$，可得被 $\tau^h$ 命中的子状态。由命中逐层回推正重叠，再用上页的界知该子状态仍在表内。归纳假设给出 $B(s,p)$ 对子状态的命中。重新拼接，父状态被 $B(s,p+m)$ 命中。两表相同，故父状态也被 $B(s,p)$ 命中。

因此同一个 $p$ 适用于这一层所有表内正重叠。重复的代换积只在归纳证明中出现，原指令无须再次出现这一段。关键量词为

$$
\exists N\ \forall\sigma\ \forall s\ \exists p\leq N\ \forall (i,j,z)\in A^2\times K,\quad \mathrm{Overlap}\ \Rightarrow\ \mathrm{Hit}_{B(s,p)} .
$$

`Nonunit.Model.pump  /  Nonunit.Model.uniform`

## 5  非幺模时，怎样取得精确的整数回归

### 先取高层整数向量

当 $|\det M|>1$ 且 $m\geq 1$ 时，像格 $M^m\mathbb{Z}^d$ 是真子格。任取一个低层整数向量，向上求原像未必得到整数。我们直接在高层取整，再乘 $M^m$。

对于自然数 $k$ 的性质 $P$，称其满足 Near，若可取有限个相位 $\alpha_i\in\mathbb{R}/\mathbb{Z}$ 和 $\delta>0$，使得只要每个 $\|k\alpha_i\|<\delta$，就有 $P(k)$。这里的范数是到零的圆周距离。对固定的 $m$，选取相位

$$
\alpha_i=\beta^{-m} f_i\,\mathrm{mod}\,1,\qquad v_i=\mathrm{round}(k\beta^{-m} f_i).
$$

令 $e=v-k\beta^{-m}f$。只要半径足够小，连续性保证 $|S(M^m e)|<1$、$\|\pi e\|_\infty<1$ 且 $|H(M^m e)|<1$。由 $M^m(\beta^{-m}f)=f$，第一个量等于整数 $S(M^m v)-k$ 的绝对值，于是

$$
S(M^m v)=k,\qquad \|\pi v\|_\infty\leq 1,\qquad |H(M^m v)-k\rho|\leq 1.
$$

第一个等式使两个符号位置精确相隔 $k$。另两个估计控制表中的位移与几何误差。相位和半径允许依赖层级。之后每次只需合并有限多组条件，取相位集合的并与各半径的最小值即可。

`Nonunit.near_round  /  Nonunit.Model.Return  /  Nonunit.Model.near`

### 选择与窗口相称的层级

给定整数 $R\geq1$，取 $l$ 使 $2RL\leq\beta^l\min_i\ell_i$，同时使 $\beta^l$ 至多为 $R$ 的固定倍数。每个 $B(0,l)(a)$ 均至少有 $2R$ 个字母。用统一重合定理在第 $l$ 层取 $p\leq N$，令 $m=l+p$。可选取与 $R$ 无关的整数 $C>1$ 满足

$$
2(\beta^m L+LD+2)\leq CR\rho.
$$

`Nonunit.Model.scales  /  Nonunit/Gaps.lean`

## 6  从几何重叠得到同一网格上的相同字块

### 在两个位置同时切分

固定上页的层级与回归时间。将任意长为 $k+CR$ 的合法窗口嵌入 $B(0,m)(u)$，起点记为 $b$，其中 $u$ 在第 $m$ 层合法。这一嵌入可由本原性把窗口推至足够高层得到。

设 $c=\beta^m$，取 $t=b\rho+cL+LD+2$。总长度的误差界和上页尺度不等式保证以下两点都落在高层字 $u$ 的几何区间中。

$$
t/c,\qquad t/c+H(v).
$$

在 $u=xir=yjs$ 中分别取包含两点的半开字母区间 $i,j$。把第二个区间平移 $-H(v)$ 后，两区间具有正长度的交集。相对位移为 $z=-v+P(y)-P(x)$。两段前缀投影各至多为 $D$，故 $z\in K$。

### 精确位置差

重合表给出 $B(l,p)(i)=ear'$ 和 $B(l,p)(j)=fas'$，且 $P(e)=M^p z+P(f)$。再次代换后，两个相同的 $B(0,l)(a)$ 之前的前缀计数之差为

$$
M^l\left(M^p(P(y)-P(x))+P(f)-P(e)\right)=M^{l+p}v.
$$

取坐标和，两个起点恰差 $k$。第一个整块包含于覆盖 $t$ 的父区间，该父区间几何长度至多为 $cL$。两端预留的误差保证第一个整块完全落在符号窗口 $[b,b+CR)$ 内。

一个长度至少 $2R$ 的整块必含一个从 $b+jR$ 开始的完整网格块。故对原窗口 $w$ 有

$$
\exists\,j<C,\quad \forall\,0\leq h<R,\qquad w_{jR+h}=w_{jR+h+k}.
$$

事实上，取不早于整块起点的第一个网格点，它距起点小于 $R$，其后的 $R$ 个字母仍在整块中。对固定 $R$，同一组回归条件适用于每个窗口。网格编号 $j$ 可随窗口改变。

`Nonunit.Model.length_match  /  Nonunit.Model.placement  /  Nonunit.Model.gaps`

## 7  从相同字块到唯一不变测度

### 逐级压低不匹配比例

令 $q=1-1/C$。同时施加尺度 $1,C,\ldots,C^{h-1}$ 的回归条件，仍得到有限组相位和一个正半径。对这样的 $k$，任取一段长度 $C^h$ 的窗口，和它右移 $k$ 后的窗口逐字比较。

把窗口等分成 $C$ 块，其中至少一块完全相同。对余下各块再用上一级估计。由归纳，不匹配比例至多为 $q^h$。该界在所有起点及轨道上一致，随 $h$ 趋于无穷而趋于零。

`Nonunit.Chunks.sparse  /  Nonunit.Sparse.mean  /  Nonunit.Gaps.mean`

### 连续观测的平均回归

设 $g$ 是 $X\times X$ 上在对角线消失的实连续函数。对任意 $\varepsilon>0$，紧集 $\{g\geq\varepsilon/2\}$ 可由有限多个“某坐标不同”的开集覆盖。把这些坐标上的不匹配比例求和，得到某个 $R>0$ 及一组回归条件，使所有满足条件的 $k$ 均有

$$
\forall x\in X,\qquad \frac{1}{R}\sum_{t=0}^{R-1}g(T^t x,T^{t+k}x)\leq\varepsilon.
$$

### 从平均回归到唯一性

把相位合成有限维环面上的一点。由紧性，回归时间的间隔有界，即每个 $n$ 都能找到 $0\leq i<M_0$ 使 $n+i$ 为回归时间。

对实连续函数 $f$ 取 $g(x,y)=|f(x)-f(y)|$，以误差 $\varepsilon/2$ 得到长度 $R$。再将 $R$ 项均值作 $N$ 项均值。沿轨道平移 $n+i$ 的变化至多 $\varepsilon/2$，去掉末尾的 $i$ 步至多增加 $2M_0\|f\|_\infty/N$。取 $N$ 足够大，由轨道稠密可知二重均值的全空间振幅至多 $\varepsilon$。不变测度保持积分，所以任意两个不变概率对 $f$ 的积分相同。存在性由紧空间上的连续自映射得到。

`Nonunit.Near.syndetic  /  Nonunit.Mean.oscillation  /  Nonunit.Mean.unique`

## 8  从平均回归到整个复平方可积空间

### 构造有正质量的加权均值

令 $U$ 为移位的 Koopman 等距算子，$x$ 为连续复函数在 $L^2(\mu)$ 中的像。对观测差的模平方使用平均回归，再积分并用测度不变性。对每个 $\varepsilon>0$，有有限维环面中的 $\alpha$ 和 $\delta>0$ 使

$$
\|k\alpha\|<\delta\quad\Longrightarrow\quad\|U^k x-x\|_2\leq\varepsilon .
$$

取 $\psi(y)=\max(0,\delta-\|y\|)$，定义

$$
b_n=\frac{1}{n}\sum_{t=0}^{n-1}\psi(t\alpha),\qquad A_n=\frac{1}{n}\sum_{t=0}^{n-1}\psi(t\alpha)U^t x.
$$

权重非零处均为回归时间，故 $\|A_n-b_nx\|_2\leq b_n\varepsilon$。半径 $\delta/2$ 的回归间隔有界，因此沿某个正整数的所有正倍数，$b_n$ 有统一正下界。

### 傅里叶逼近

把权重换成一个特征标 $\chi$，相应向量均值就是算子 $\chi(\alpha)U$ 的遍历均值。由均值遍历定理，其极限 $y$ 满足 $\chi(\alpha)Uy=y$。若 $y$ 非零，它是 $U$ 的特征向量，零向量也属于线性张成空间。有限个特征标的线性组合给出同样结论。

三角多项式可以一致逼近 $\psi$。等距性保证向量均值误差不超过权重误差乘 $\|x\|_2$。故 $A_n$ 到闭特征张成空间的距离趋于零。沿上述子列除以 $b_n$，得到 $x$ 到该空间的距离至多为任意给定的 $\varepsilon$。连续函数在 $L^2$ 中稠密，结论成立。

双向系统投影到未来坐标所得映射连续、满射并交织移位。极小性和平均回归都传到单向系统。上面的证明只用等距性，因此也适用于单向移位。

`Nonunit.Mean.returns_L2  /  Nonunit.mono_limit  /  Nonunit.recover`

`Nonunit.Mean.pure  /  Nonunit.DataOK.both`

## 9  具体例子与形式化核对入口

### 一个行列式为二的非平稳例族

在两个字母上取如下不同的代换。任取无限布尔序列，在每一层分别选用其中之一。

$$
\sigma_0:\ 0\mapsto 0001,\ 1\mapsto 01,\qquad \sigma_1:\ 0\mapsto 1000,\ 1\mapsto 10 .
$$

共同矩阵的两列分别是 $(3,1)^\mathsf{T}$ 和 $(1,1)^\mathsf{T}$。它逐项为正，行列式为 $2$。特征多项式及其根为

$$
X^2-4X+2,\qquad \beta=2+\sqrt{2},\quad \beta'=2-\sqrt{2}.
$$

多项式在有理数域不可约，且第二个根介于零和一之间。Lean 分别验证规则不同、矩阵本原、行列式和不可约 Pisot 条件，再把一般定理用于所有顺序。这个例子允许非周期且不回归的指令。

`Nonunit.Example.different  /  Nonunit.Example.determinant`

`Nonunit.Example.pisot  /  Nonunit.Example.all_orders`

### 复核建议

先看 Review/Statement.lean。它只导入 Mathlib，直接写出两个移位、唯一不变概率和谱结论。这里要求特征函数非零且特征值模长为一。由等距性和 $Ug=cg$，只要 $g\ne 0$ 就有 $\|g\|=|c|\,\|g\|$，故 $|c|=1$。Review/Proof.lean 证明了这份独立命题。

`Review.Claim  /  Review.verified  /  ReviewAudit.lean`

数学复核建议从统一重合、整数回归与精确位置差读起，再看谱论推导。

`Nonunit/Uniform.lean  /  Nonunit/Returns.lean  /  Nonunit/Placement.lean`

`Nonunit/Mean.lean  /  Nonunit/Fourier.lean  /  Nonunit/Density.lean`

### 结论边界

本证明针对共同关联矩阵、特征多项式不可约的情形。回归条件中的有限环面用于逼近，各尺度可以使用不同相位。证明没有给出指定的实数与 $p$ 进几何模型、瓦片铺砌或边界结构。不同层使用不同关联矩阵的情形也不由本定理直接推出。
