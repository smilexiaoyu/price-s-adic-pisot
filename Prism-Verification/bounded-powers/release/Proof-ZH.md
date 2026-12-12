# 有界变幂 S-adic Pisot 系统的纯离散谱

同一矩阵的正幂可以逐层变化，每一层的字母排列完全任意。

## 主定理

设 $A$ 为有限字母表，$d=|A|\geq 2$。非负整数矩阵 $M$ 本原，特征多项式在 $\mathbb{Q}$ 上不可约，Perron 根 $\beta>1$ 为 Pisot 数。给定 $Q\geq1$，在每层任取代换 $\sigma_k$，按列计数的关联矩阵满足
$$M(\sigma_k)=M^{q_k},\qquad 1\leq q_k\leq Q.$$
则下述双向合法移位有唯一不变 Borel 概率测度，并在此测度下具有纯离散谱。特别地，结论对 $|\det M|>1$ 成立。证明也允许行列式为单位。不可约性和扩张根保证行列式非零，故每列非零，非擦除自动成立。

## 原始动力系统

记 $B_{s,m}=\sigma_s\cdots\sigma_{s+m-1}$，最右端代换先作用，空块为恒等代换。设 $\mathcal{L}_s$ 为所有 $B_{s,m}(a)$ 的有限连续因子之集，其中 $m\geq0$，$a\in A$。取
$$X=\{x\in A^{\mathbb{Z}} : x[z,z+m)\in\mathcal{L}_0\ \forall z,m\},\qquad (Tx)_i=x_{i+1}.$$
结论中的唯一性遍及全部移位不变概率。纯离散谱指复空间 $L^2(X,\mu)$ 中 Koopman 算子 $g\mapsto g\circ T$ 的特征向量的线性包稠密。

## 证明的关键

在真实代换层级记录一张有限表，每一项表示给定重叠是否已找到同标签、同位置的后代。若两张表一致，把中间块暂时重复。平稳定理保证重复后命中，沿真实切口做归纳即可把命中移回较短前缀。整个论证不要求任何指令块在未来再次出现。

一个关键的量词次序是先给出统一常数，再任取指令和尾部，最后选择一个同时适用于池内全部正长重叠的真实切口。这个切口允许随尾部移动。第 3 页证明这一点，第 4 至 5 页给出从切口到移位谱的完整推导。

> Powers.nonunit_bounded_powers · Powers.spectrum · Powers.finite_alphabet
> Price.Directive.space · Price.Directive.shift · Price.PureSystem

---

# 从层级到累计指数

## 代数与尺度

设 $P(u)$ 为词的计数列向量。用 $m$ 记录实际层数，矩阵与高度另用
$$E(s,m)=\sum_{t=0}^{m-1}q_{s+t},\quad m\leq E(s,m)\leq Qm,\quad M(B_{s,m})=M^{E(s,m)}.$$
拼接给出 $E(s,m+r)=E(s,m)+E(s+m,r)$。固定 $s$ 时，$E(s,m)$ 严格递增。由于 $M$ 有正幂且无零列，充分高的幂都逐项正，故每个正幂都本原。

若整数 $a>0$，则 $\mathbb{Q}(\beta^a)=\mathbb{Q}(\beta)$。事实上，$\beta$ 在前一域上的任一共轭根都与它有同一 $a$ 次幂，故模大于一。Pisot 条件迫使它等于 $\beta$，可分性给出次数一。因此 $\beta^a$ 的次数仍为 $d$，其最小多项式就是 $M^a$ 的特征多项式，其余根的模小于一。

取右 Perron 向量 $f$，归一化为分量和一，取正左 Perron 向量 $\ell$。记 $H(z)=\ell z$，$\rho=H(f)>0$，$L=\sum_i\ell_i$。于是 $H(M^a z)=\beta^a H(z)$。为复用 Prism 的矩阵引理，Lean 先任选一条关联矩阵为 $M$ 的辅助代换。它只提供矩阵数据，即使实际序列从未使用指数一也适用。

## 所有尾部共享一个偏差界

置 $\pi z=z-(\sum_i z_i)f$，$e_j$ 为标准基向量。Prism 的横向收缩结论给出
$$U_a=\sum_{i,j}|(\pi M^a e_j)_i|,\qquad \sum_{a\geq0} U_a<\infty.$$
令 $K$ 为 $M,\ldots,M^Q$ 的最大列和。切分一个合法因子，每层至多留下两个不完整字母像，各长至多 $K$。中间完整部分继续向高层切分，最顶层至多留一个字母。来自第 $r$ 层的字母按 $M^{E(s,r)}$ 计数。由于这些指数互异，
$$\Vert\pi P(u)\Vert_\infty\leq (2K+1)\sum_{r=0}^{m} U_{E(s,r)}\leq (2K+1)\sum_{a\geq0}U_a\leq D.$$
这里 $D$ 还可扩大以包含辅助代换的界。由此 $|H(P(u))-|u|\rho|\leq LD$。

> Powers.Bank.mat_eq_pow · Powers.Bank.uniform_discrepancy_of_summable
> Powers.Good.frame · Powers.Frame.pisotB · Powers.Frame.lens

---

# 有限池与统一重合

## 位移和真实切口

状态 $(i,j,z)$ 中 $z\in\mathbb{Z}^A$。两段为 $[0,\ell_i]$ 与 $[H(z),H(z)+\ell_j]$，只考虑正长度相交。令
$$\mathcal{P}=\{z\in\mathbb{Z}^A: |H(z)|\leq L,\quad \Vert\pi z\Vert_\infty\leq 1+2D\}.$$
由 $H(z)=H(\pi z)+\rho\sum_i z_i$ 可先界定分量和，再界定各整数坐标，故池有限。横向收缩给出 $k\geq1$，使所有 $a\geq k$ 和池内 $z$ 满足 $\Vert\pi M^a z\Vert_\infty\leq1$。

块 $V$ 的指数为 $a$。若 $V(i)=x i' r$、$V(j)=y j' t$，则后代位移为
$$z'=M^a z+P(y)-P(x).$$
当 $a\geq k$，正长度相交的后代仍在池中，因为正长相交控制 $H(z')$，而两个真实前缀的偏差各不超过 $D$。这里的封闭性用于长块递推。命中指存在这样的切口使 $i'=j'$ 且 $z'=0$。它给出实际位置相同的字母。子区间相交经逆缩放必推出父区间相交。

## 两张相同的表足以消去周期重复

固定指令及起点 $s$。表 $T_p$ 记录 $B_{s,p}$ 对 $A^2\times\mathcal{P}$ 全部状态的命中真假。表的总数至多 $r=2^{d^2|\mathcal{P}|}$。查看深度 $0,k,\ldots,rk$，取重复表 $T_p=T_{p+m}$，其中 $m\geq k$。记 $U=B_{s,p}$、$V=B_{s+p,m}$。

对任意池内正长重叠，Prism 的平稳正重叠定理应用于整块 $V$，得某个 $V^b$ 命中。归纳证明，池内凡被 $V^b$ 命中的状态均被 $U$ 命中。若 $b=0$，原状态已重合，用非擦除即可。若 $b>0$，剥去先作用的那次 $V$，得到被 $V^{b-1}$ 命中的真实子状态。由共同后代向上推得它有正长相交，由长块封闭性仍在池内。归纳得 $U$ 命中该子状态，拼回切口便得 $UV$ 命中原状态。两表相同，故 $U$ 已命中原状态。

因此一个真实深度 $p$ 同时适用于所有池内正长重叠，且 $E(s,p)\leq Qrk$。选取所有允许代换组成的规则集，可在指定指令之前固定池及上界。

> Powers.Frame.pool_child · Powers.Frame.periodic · Powers.Frame.pump
> Powers.Frame.uniform · Powers.uniform_all · Nonunit.Model.control

---

# 把真实重合放进指定窗口

## 截取尺度的超量

记统一重合指数上界为 $N$，令 $K_0=2L/\min_i\ell_i$。给定正整数 $R$，选 $m$ 使 $\beta^m\leq R K_0<\beta^{m+1}$。沿实际指令取首个 $l$ 使 $E(0,l)>m$，再在尾部 $l$ 取上一页的深度 $p$。于是
$$m+1\leq E(0,l)\leq m+Q,\quad a=E(0,l+p)\leq m+Q+N.$$
由 $H(P(u))\leq L|u|$，每个 $B_{0,l}(i)$ 的长度至少为 $2R$。置 $c=\beta^a$。只需取固定整数 $C>1$ 满足
$$C\rho\geq 2(K_0\beta^{Q+N}L+LD+2),\qquad W=CR.$$
则 $W\rho\geq2(cL+LD+2)$。层级 $l$ 依赖于指令，常数 $C$ 对所有指令通用。

## 返回向量与有限池的覆盖

Prism 的返回引理给出零点的一个 Bohr 邻域。对其中每个非负返回时间 $k$，存在整数向量 $v$，满足
$$\sum_i(M^a v)_i=k,\qquad \Vert\pi v\Vert_\infty\leq1,\qquad |cH(v)-k\rho|\leq1.$$
具体地，使 $k\beta^{-a}f$ 的所有坐标充分接近整数，取整得到 $v$。横向误差与高度误差由连续性控制，分量和误差严格小于一时，由整数性得到精确等式。

在 $u\in\mathcal{L}_{l+p}$ 的展开词 $B_{0,l+p}(u)$ 中，设从 $b$ 开始容得下 $k+W$ 个字母。置 $T=b\rho+cL+LD+2$。展开词高度至少为 $(b+k+W)\rho-LD$，故 $T/c$ 和 $T/c+H(v)$ 都在 $[0,H(P(u)))$ 内。按半开字母区间定位，设两处前缀及标签分别是 $x,i$ 和 $y,j$。

把第二处平移 $-H(v)$ 后，两段包含同一点，且该点严格位于各自右端点之前，故有正长相交。对应位移恰为 $z=-v+P(y)-P(x)$。两个前缀都合法，所以 $\Vert\pi z\Vert_\infty\leq1+2D$，物理高度也由重叠控制。这就验证了实际调用统一重合时的池成员资格。

> Powers.Bank.cross · Powers.Frame.scales · Nonunit.Model.near
> Powers.Frame.cover · Powers.Frame.placement · Powers.Frame.pool_child

---

# 从命中切口到纯离散谱

## 返回时间是精确的字母数

上页所得状态由 $B_{l,p}$ 命中。设这一块中两处相同标签 $a_0$ 之前的前缀为 $e,f'$，记 $b_1=E(l,p)$、$b_0=E(0,l)$。由命中定义，
$$P(e)=M^{b_1}(-v+P(y)-P(x))+P(f').$$
继续施加 $B_{0,l}$ 后，两处出现同一个长词 $V=B_{0,l}(a_0)$。若其前缀为 $X,Y$，则
$$P(Y)-P(X)=M^{b_0}(M^{b_1}(P(y)-P(x))+P(f')-P(e))=M^a v.$$
求和得到 $|Y|-|X|=k$。这一步把实际字母位置与物理长度区分开来。

## 窗口边界与 Gaps

第一次出现的整个 $V$ 位于展开的父字母 $i$ 内。该父字母区间包含 $T$，且长度至多 $cL$。所以 $H(P(X))\geq T-cL$，且 $H(P(XV))\leq T+cL$。结合偏差界和 $W\rho$ 的下界，得到 $b\leq |X|$ 和 $|XV|\leq b+W$。

任一合法词都能嵌入充分深的字母像，因为尾部的充分长矩阵积逐项正。令 $b$ 为嵌入起点。由于 $|V|\geq2R$，在第一个副本内可取一个长 $R$ 的格块，起点相对 $b$ 为 $jR$，其中 $j<C$。另一个副本的对应格块恰好右移 $k$。这就是原定义的 Gaps。

## 唯一性与谱

充分深的字母像都包含给定合法词，切掉任意长因子的两端残段即得一致复现。字母像长度趋于无穷，居中取紧致极限给出双向点，因此系统非空且每条正向轨道稠密。

复用 Prism 的 Gaps.mean 与 Mean.pure。前者在 $C$ 个子块中消去一个完全匹配块，反复取有限个 Bohr 邻域的交，使失配比例降至 $((C-1)/C)^r$。后者由平均返回与稠密轨道推出不变概率唯一，并用环面上的三角多项式加权平均恢复稠密的特征向量张成空间。任意有限类型可双射编号，矩阵重标保幂与特征多项式，词的映射保持真实切口，因而可把匹配块逐坐标拉回原字母表。

> Powers.Frame.length_match · Powers.Frame.gaps · Powers.Good.pure
> Nonunit.Gaps.mean · Nonunit.Mean.pure · Powers.finite_alphabet

---

# 三项对照与结论边界

## 共同矩阵与任意两阶切换

当 $Q=1$，有 $E(s,m)=m$，得到 Prism 共同关联矩阵定理的双向谱论结论。当 $Q=2$，每步可任取矩阵为 $M$ 或 $M^2$ 的代换。整个证明只在计数向量和高度上取矩阵幂，切口一律来自原词。

## 最小非幺模回归

取 $M$ 的两列为 $(3,1)$ 和 $(1,1)$。其特征多项式为 $X^2-4X+2$，根为 $2\pm\sqrt{2}$。令
$$\sigma=(aaab,ab),\quad \tau=(a^{10}b^4,a^4b^2),\quad M(\sigma)=M,\quad M(\tau)=M^2.$$
行列式分别为 2 和 4。若 $\tau$ 能分解，则 $\tau(a)$ 的开头必须是一段长度 2 或 4 且恰含一个 $b$ 的字母像，但其前十个字母全是 $a$。Lean 分别验证计数、行列式、不可拆分性及任意无限切换的谱结论。

另用精确二次域运算复算有限证书。取 $H(x,y)=(1+\sqrt{2})x+y$，$G(x,y)=(1-\sqrt{2})x+y$。以正长度重叠及 $|G(z)|\leq10/(3-\sqrt{2})+\sqrt{2}$ 选出 68 个状态，覆盖第 4 页用到的位移。深度 0 至 4 对所有规则串取最少命中数，依次为 2、8、24、60、68。此项独立计算的范围与递推见随包回归说明。

## 为什么旧反例不适用

2019 年猜想 3.5 的反例使用列向量 $(2,1),(1,1)$ 构成的幺模矩阵，行列式为 1。记其扩张根为 $\lambda$。在第 $2^j-1$ 层插入指数 $k_j=N_j+10-j$，其中 $N_j\geq10j$，故 $k_j\geq9j+10$。排序代换产生任意长的单字母段，破坏跨尾部的统一偏差界。

本证明在第 2 页用 $Q$ 界定残段长度，第 3 页用它将实际层数上界转成累计指数上界，第 4 页用它限制首次越界的超量。旧例的单步倍率 $\lambda^{k_j}$ 无界。该例的 Lean 声明验证铺砌反例，谱论反驳另见原书面稿。

> Powers.one · Powers.two · Powers.Regression.no_split · Powers.Regression.switching
> Prism PR 4 / 464c51b1c25b   ·   Counterexample PR 1 / 263c7b5abffb
