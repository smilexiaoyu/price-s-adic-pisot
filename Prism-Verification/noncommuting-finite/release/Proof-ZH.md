# 有限字母表的非交换 S-adic 谱定理

## 定理及形式化终点

固定一个至少有两个字母的有限字母表 \(A\)，以及有限指标集 \(J\)。
设 \(F_j\in\mathrm{Mat}_{A}(\mathbb Z)\) 为非负、非奇异矩阵。
假设存在整数 \(L\ge1\)，使每个按原次序相乘的长度 \(L\) 乘积
\[
P=F_{w(0)}\cdots F_{w(L-1)}
\]
均逐项为正，且
\[
c(P):=\|C_2(P)\|_1<m(P):=\min_j\sum_i P_{ij}.
\]
其中 \(C_2(P)_{(i,j),(a,b)}=P_{ia}P_{jb}-P_{ib}P_{ja}\)，两对指标均递增，
\(c(P)\) 是其最大绝对列和。

任取代换指令 \(\sigma\)，每层的列计数关联矩阵属于 \(F\)。
令 \(X_\sigma\) 为所有双向词组成的集合，其每个有限窗口都出现于某个
\(\sigma_0\cdots\sigma_{n-1}(a)\)。则该原双向移位存在唯一不变概率测度，
并且该测度下 Koopman 算子的特征函数线性张成稠密子空间。

Lean 最终声明是 **Sadic.finite_alphabet**，其结论直接为：

~~~lean
Price.PureSystem (Price.Directive.shift σ 0)
~~~

**Sadic.finite_family** 是任意维 \(A=\mathrm{Fin}\,d\) 的同一定理；
**Sadic.Example.all_orders** 是指定三字母矩阵的全部词序、全部切换结论；
**Sadic.binary_finite_family** 是 \(d=2,L=1\) 的精确特化。

正式接口以“\(c(P)<\sum_i P_{ij}\) 对每一列 \(j\)”表达 \(c(P)<m(P)\)。
有限字母表用固定编号 `e := Fintype.equivFin A`，具体定义为
`c2norm (Matrix.reindex e e P)`，再对编号后的递增指标对取子式。
改变编号只排列行列并改变子式符号，最大绝对列和不变；这是表示的数学说明，
本项目没有另行导出一个编号不变性的 Lean 定理。
最终接口甚至不必另列生成矩阵非负：指令中实际使用的每一矩阵都是词的计数矩阵，
已经非负。所有生成矩阵的非奇异性及所有长度 \(L\) 块的两个不等式仍直接列在假设中。
没有交换性、共同 Perron 向量、指令复现、PRICE 或重合假设。

## 1. 分组保留原语言

对应模块：**Grouping**、**Products**。

记 \(B_{s,n}=\sigma_s\cdots\sigma_{s+n-1}\)，其中词代换复合按实际次序进行。
定义 \(\delta_s=B_{sL,L}\)。flatMap 的结合律给出
\[
B^\delta_{s,n}=B^\sigma_{sL,nL}.
\]
这就是 **group_block**；**orderedProduct** 与 **mat_eq_ordered** 保持同一左到右次序。

还须证明原指令中间层的词不会丢失。每个原块的矩阵行列式为各层行列式的乘积，
因而非零（**nonsingular_block**）。如果字母 \(a\) 不在这个块任何像词中出现，
对应的矩阵行全为零，矛盾（**letter_in_block**）。因此任何层 \(n\) 的整像词都嵌入
任意更深层 \(k\ge n\) 的某个像词（**block_in_deeper**）。

原深度 \(n\) 的有限因子于是可继续到原深度 \(nL\)，这是分组指令的深度 \(n\)。
反向包含由上面的复合恒等式直接得到。因此
\[
\mathcal L(\delta,s)=\mathcal L(\sigma,sL).
\]
**language_group** 和 **space_group** 分别证明语言及原双向词空间的相等。
**pure_of_group** 使用相同子集上的同一个坐标平移传递 PureSystem；
它没有另造一个仅与原系统相关的动力系统。

长度 \(L\) 的有序生成块构成有限族。每块非奇异、正且满足复合范数严格界。
以下先证明这样一个正矩阵有限族的定理，再用 **group_matrix_choice** 和
**pure_of_group** 返回原指令。

## 2. 兼容频率与任意维绝对收缩

对应模块：**Frequencies**、**Normalize**、**Compound**、**Transport**。

对正矩阵 \(M\) 与概率向量 \(g\)，归一化 \(Mg\) 得到概率向量。
任意有限链都可由末端的概率向量向前归一化构造。
概率单纯形的可数乘积紧致，有限链约束闭且具有有限交性质，
故存在一整条兼容频率 \(f_s\)：
\[
f_s\ge0,\quad\sum_i f_s(i)=1,\quad M_s f_{s+1}=r_s f_s,\qquad r_s>0.
\]
这就是 **frequencies**。有序复合给出 **between_block**，
即 \(P_{s,n}f_{s+n}=r_{s,n}f_s\)。并未要求 \(f_s\) 与 \(s\) 无关。

定义
\[
W(x,g)=\sum_{a<b}|x_a g_b-x_b g_a|.
\]
**wedge_mul** 是逐坐标的二阶 Cauchy–Binet 恒等式，
**compound2_mul** 给出 \(C_2(MN)=C_2(M)C_2(N)\)，
**c2norm_mul_le** 给出范数次乘性。于是
\[
W(Mx,Mg)\le c(M)W(x,g).
\]

正矩阵的有限族中可选择 \(0\le q<1\)，使每个矩阵每一列均满足
\[
c(M)\le q\sum_iM_{ij}.
\]
按 \(g_j\) 加权求和，并用 \(\sum f_i=\sum g_j=1\)，得到
\[
r=\|Mg\|_1=\sum_j\Bigl(\sum_iM_{ij}\Bigr)g_j,\qquad c(M)\le qr.
\]
当 \(Mg=rf\) 时，遂有 \(W(Mx,f)\le qW(x,g)\)。
**wedge_decay_one** 与 **wedge_decay** 正是这一估计及其沿真实有序积的迭代。

置 \(\pi_f z=z-(\sum_i z_i)f\)。坐标恒等式
\[
(\pi_fz)_i=\sum_j(z_i f_j-z_jf_i)
\]
与 \(f\ge0,\sum f_i=1\) 给出
\[
|(\pi_fz)_i|\le W(z,f),\qquad W(z,f)\le\|z\|_1.
\]
故对每个整数计数向量 \(z\in\mathbb Z^d\)，**decay_raw** 为
\[
\boxed{\quad
|(\pi_{f_s}(P_{s,n}z))_i|\le q^n\|z\|_1.
\quad}
\]
右边没有除以 \(P_{s,n}\) 的伸长率，所以这是绝对横向收缩。
迭代的量是 \(W\)，不会在每一步引入维数因子。
若需要普通投影的 \(\ell^1\) 范数，求和便得 \(d q^n\|z\|_1\)，
维数因子只在最后出现一次。

## 3. 每个非空好块都是不可约 Pisot

对应模块：**Good**、**PisotAlgebra**、**Pisot**。

**Good** 仅封装正性、行列式非零，以及 \(c(P)\) 小于每个列和。
它不含任何 Pisot 或动力学结论。

对非负矩阵，一般列和估计为
\[
\sum_i(MN)_{ij}=\sum_k\Bigl(\sum_iM_{ik}\Bigr)N_{kj},
\qquad m(MN)\ge m(M)m(N).
\]
源码 **Good.mul** 使用它的整数逐列版本：
\(c(M)+1\le\operatorname{colsum}_k(M)\) 及
\(c(N)+1\le\operatorname{colsum}_j(N)\)，故
\[
c(MN)\le c(M)c(N)
<(c(M)+1)(c(N)+1)\le\operatorname{colsum}_j(MN).
\]
因此所有非空有序好块仍为 Good，无需交换。

正矩阵已有正右、左 Perron 向量 \(f,\ell\)。列和加权平均给出
\(\beta\ge m(P)>c(P)\)，而正整数条目与 \(d\ge2\) 给出 \(\beta>1\)。
**Good.perron** 直接从不假定 Pisot 性的基线 Perron 定理构造这些数据。
Lean 不另定义最小列和，而由逐列不等式直接证明所需的两个严格下界
\(\beta>c(P)\)、\(\beta>1\)，并给出正左右向量及相应特征方程。

若 \(Pv=\mu v\)，则复数版楔积界给出
\[
\beta|\mu|W(v,f)\le c(P)W(v,f).
\]
当 \(|\mu|\ge1\)，严格界迫使 \(W(v,f)=0\)，即 \(v\) 与 \(f\) 共线，
从而非零特征向量对应的 \(\mu\) 只能等于 \(\beta\)。

还须排除 Perron 根的代数重数大于一。令 \(T=P-\beta I\)、
\(L(v)=\ell\cdot v\)。有 \(LT=0\) 且 \(L(f)>0\)。
若 \(T^k v=0\)，对 \(k\) 归纳：上一层给出 \(Tv=cf\)，
再施加 \(L\) 得 \(c=0\)。因此全部广义特征空间就是 \(\mathrm{span}(f)\)。
**simple_root_of_eigenline** 据此证明根重数为一。

特征多项式首一、整数系数、常数项非零。若在有理数上可约，Gauss 引理给出首一整数因子。
因 Perron 根为单根，其中一个非恒定因子不含该根；其所有根的模小于一，
所以非零整数常数项的绝对值小于一，矛盾。
这由 **int_pisot_polynomial_irreducible** 完成；**Good.pisot** 汇总全部结论。
详细声明对应证明见 evidence/Pisot-Block-Proof-ZH.md。

此步骤不需要行列式绝对值大于一，也不需要取比一个好块更长的块。

## 4. 统一偏差界、整数池与实际覆盖

对应模块：**Balance**、**Pool**、**Signs**。

有限族给出所有像词长度的统一上界 \(K\ge1\)。
单位计数向量的原始 \(\ell^1\) 范数为一，故 **col** 将绝对收缩应用于每个完整像词：
其投影各坐标至多 \(q^n\)。把一个真实因子逐层拆为两个边缘和中间整像词，
边缘长度各至多 \(K\)，几何级数求和得到所有尾部统一的偏差界
\[
D=(2K+1)\sum_{n\ge0}q^n.
\]
这就是 **discrepancy**，覆盖真实语言中的全部因子。

兼容等式和正整数条目又给出 **Bounds.ratios**：
\(f_s(i)\le Kf_s(j)\)。
令
\[
R=(1+2D)(1+K),\qquad
\mathcal P=\{z\in\mathbb Z^d:\ |z_i|\le R\ \forall i\}.
\]
**finite_pool** 证明这是有限整数池。

关键覆盖结论不是“任意实位移都在池中”。定义 Straddles 为向量至少有一个非正坐标、
至少有一个非负坐标。若 \(|\pi_fz|_\infty\le1+2D\) 且 Straddles 成立，
频率比界给出 \(|z_i|\le R\)（**box**）。
因而当 \(x,y\) 为真实尾部因子、\(|\pi_f v|_\infty\le1\)，且
\[
z=v+\operatorname{pop}(y)-\operatorname{pop}(x)
\]
满足 Straddles 时，\(z\in\mathcal P\)（**child**）。

实际所需的两处覆盖均从这里推出：一处是重合回推的真实前缀后代，
其 Straddles 由已经存在的命中推出；另一处是最后整数块匹配的两个真实前缀，
其 Straddles 由真实正长度相交推出。没有把覆盖当作主定理假设。

## 5. 两端点转换与重复命中表

对应模块：**Signs**、**Periodic**、**Uniform**。

选 \(k\ge1\)，使 \(q^m d(1+R)<1\) 对所有 \(m\ge k\) 成立。
**control** 将绝对收缩同时施加于池内 \(z\) 及两个整数端点
\(e_i-z,z+e_j\)。这些向量的原始 \(\ell^1\) 范数均至多 \(d(1+R)\)。

记 \(\operatorname{wt}_U(v)=\mathbf1^T Uv\)，其权重是实际底层整数像长。
某后切口的真实正重叠严格表达为
\[
\operatorname{wt}_{UV}(e_i-z)>0,\qquad
\operatorname{wt}_{UV}(z+e_j)>0.
\]
由于 \(U\ge0\)，每个 \(Vv\) 至少有一个正坐标。
**clear_sign** 证明：整数向量有一个正坐标且所有投影误差严格小于一，
则它的全部坐标非负。证明先排除总坐标和为负，再由每个坐标大于 \(-1\) 使用整数性。
所以 \(Vv\ge0\) 且非零。对 \(V\) 自己的正左 Perron 向量，
\(\ell(Vv)>0\)，由 \(\ell V=\beta\ell\) 得 \(\ell(v)>0\)。
**transfer** 与 **overlap_of_ends** 因此保留了真正的正长度重叠。
真实尾部频率与这个周期块的 Perron 向量始终是不同的数据。

对固定尾部 \(s\)，把长度 \(p\) 的真实有序块 \(B_{s,p}\) 在有限集合
\(A\times A\times\mathcal P\) 上的命中真值记为一张布尔表。
命中要求真实后代同标签、整数计数位置相同，不按变化的长度坐标分类。
若所有可能表数为 \(r\)，则切口 \(0,k,\ldots,rk\) 中有两张表相同，
分别位于 \(p\) 与 \(p+m\)，且 \(m\ge k\)。

取实际夹在其间的有序词代换 \(T=B_{s+p,m}\) 作临时周期块。
它是不可约 Pisot，上一段转换保留正重叠；于是复用基线
**exists_common_descendant_of_overlap**，得到某个 \(T^h\) 的真实命中。

**pump** 对 \(h\) 归纳把命中推回原指令。展开第一份 \(T\) 后，
后代位移是
\[
z'=M_Tz+\operatorname{pop}(y)-\operatorname{pop}(x).
\]
收缩控制第一项，真实前缀的偏差控制后两项，而已经存在的周期命中强制 Straddles；
因此 **child** 保证后代仍在同一池中。归纳与两张表相等完成回推。
在这一步，原始正重叠条件已被清除；不要求每个后代再次通过周期长度转换。

**uniform** 最终给出 \(N=rk\)：对任何指令、任何尾部，都有 \(p\le N\)，
其真实块命中池内全部实际正重叠。准确量词为
`Cross (mat σ 0 (s+p)) i j z → Hit (B σ s p) i j z`，其中 `z ∈ pool K q`；
使用的正是这个后切口的真实底层长度。周期化只在这一反证/回推论证中临时使用，
没有用周期指令的成功代替任意切换的结论。

## 6. 恰好相隔 k 个字母

对应模块：**Returns**、**Placement**。

设实际层矩阵为 \(T=P_{0,m}\)，由兼容频率有 \(Tf_m=r f_0\)。
令 \(v=r^{-1}f_m\)，则 \(Tv=f_0\)。
对每个固定层数 \(m\)，基线 Bohr 返回的取整工具给出有限集合
\(S\subset\mathbb R/\mathbb Z\) 及 \(\delta>0\)。对所有满足
\(\|ka\|<\delta\ (a\in S)\) 的自然数 \(k\)，存在整数向量 \(z\)，
使误差 \(e=z-kv\) 同时满足
\[
\left|\sum_i(Te)_i\right|<1,\qquad
|\pi_{f_m}e|_\infty<1.
\]
因为 \(\sum f_0=1\)，第一个式子是
\[
|\mathbf1^T Tz-k|<1.
\]
其中两项都是整数，因此 **near** 得到精确等式
\(\mathbf1^T Tz=k\)，并保留 \(|\pi_{f_m}z|_\infty\le1\)。
这一结论正是 `Near (Return σ f m)`；并非断言所有自然数都允许这种整数返回。

**placement** 在真实展开词的整数位置 \(b+W/2\) 和 \(b+W/2+k\)
选择所在的两个父字母；这里 \(W/2\) 是自然数整除。
由两个真实前缀和返回向量构造位移，先用真实长度验证严格相交，
由 **cross_signs** 得到 Straddles，再用 **child** 证明属于池，
最后调用已经选好的 **uniform** 命中块，得到共同后代字母。

最后 **length_match** 从计数向量恒等式推出两个实际前缀长度满足
\[
|Y|=|X|+k.
\]
所以两段相同的真实像词的起点恰好相隔 \(k\) 个字母。
这里没有把物理位置接近当作整数位置相同。

## 7. 实际尺度、Gaps 与完整谱结论

对应模块：**Language**、**Scale**、**Gaps**、**Positive**。

正矩阵与至少两个字母保证真实像词长度增长，并推出语言的统一复现、原双向空间非空及极小性。
这些是 **Positive.growth**、**uniform_recurrence**、**nonempty**、**minimal** 的结论，
不是对指令序列额外施加复现条件。

对目标窗口长度 \(R_0>0\)，取所有底层像长第一次达到 \(2R_0\) 的真实层数 \(l\)。
每步像长上界 \(K\) 以及同层各列长的可比性，控制第一次越阈值的超量；
再增加至多 \(N\) 层仍有统一 \(C R_0\) 上界。
这就是 **Bounds.scales**，全程使用整数列长，不使用固定伸长率或共同 Perron 向量。

把上一节的两段等词放入这个尺度，**gaps** 得到基线的 Gaps 条件。
**Bounds.pure** 只复用已有链条
\[
\text{Gaps}\ \Longrightarrow\ \text{Mean}\ \Longrightarrow\ \text{PureSystem},
\]
并传入刚证明的非空性、极小性和原移位的连续性。
**family_bounds** 从有限生成族的原始列和及二阶复合范数构造 \(K,q\)；
**positive_finite_family** 由此消去全部辅助条件。

最后应用第 1 节的分组语言相等，以及 **pure_of_rename** 对有限字母编号的可测共轭传递，
得到原字母表、原合法定义上的 **finite_alphabet**。

Price.PureSystem 的展开包含一个不变概率测度及其 L² 纯离散谱，
并断言每一个不变概率测度都等于它。唯一性不局限于已经满足谱性质的测度。

## 8. 两项验收

三字母矩阵为
\[
M=\begin{pmatrix}1&2&0\\2&2&2\\1&0&1\end{pmatrix},\qquad
N=\begin{pmatrix}2&1&3\\3&3&3\\0&1&0\end{pmatrix}.
\]
**Regression** 精确证明 \(\det M=2,\det N=3,MN\ne NM\)。
单步各有零条目，且 \(c(M)=8\) 大于第三列的列和 3，
\(c(N)=12\) 大于第一列的列和 5；因此 \(L=1\) 不满足条件，这里采用 \(L=2\)。

| 有序块 | 二阶复合范数 | 最小列和 | 比值 |
|---|---:|---:|---:|
| \(M^2\) | 10 | 11 | \(10/11\) |
| \(MN\) | 18 | 19 | \(18/19\) |
| \(NM\) | 14 | 16 | \(14/16\) |
| \(N^2\) | 24 | 25 | \(24/25\) |

四个矩阵全部逐项正，故 \(L=2\) 满足一般定理的全部输入。
**Example.all_orders** 直接调用一般定理；它不选择任何特定词序，也没有限定切换序列长度。

在二字母时，二阶复合矩阵只有一个条目 \(\det M\)。
**c2norm_two** 证明 \(c(M)=|\det M|\)。
**binary_finite_family** 取 \(L=1\)，恢复 #7 的完整有限族条件和谱结论，
同时允许幺模生成矩阵。

## 9. 验证边界与复用范围

新源码全部放在 Higher/；PR #7 的 280 个原 Lean 源文件保持逐字相同。
核心重用是 Nonunit 的真实命中分解、平稳重合、Bohr 取整、Gaps→Mean，
以及 Price 的纯离散谱与不变概率定义及桥接。新版重新证明任意维频率、绝对收缩、
整数池、周期块代数条件、分组语言一致和总接口；没有重做谱论基础。

所有实际验证结果单独记录在 Verification.md。有限矩阵回归、Lean 源码重建、
公理依赖审计、Lean 内核回放、外部检查器回放分别记录，互不替代。
本定理是统一二阶复合收缩条件下的谱定理；它不宣称仅有逐步局部 Pisot 性就足够。


