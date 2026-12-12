# 交换矩阵族 S-adic 系统的纯离散谱

## 定理

设 $A$ 是大小 $d\geq2$ 的有限字母表，$(M_j)_{j\in J}$ 是有限个两两交换的非负整数矩阵。每个矩阵均本原，特征多项式在 $\mathbb{Q}$ 上不可约，具有一个大于 $1$ 的实根 $\beta_j$，其余根的模均小于 $1$。任取代换序列 $\sigma$，只要求
$$M(\sigma_k)_{ab}=|\sigma_k(b)|_a,\qquad M(\sigma_k)\in\{M_j:j\in J\}.$$
则双向合法移位存在唯一不变 Borel 概率测度，且相对于此测度具有纯离散谱。结论同时覆盖两个非幺模矩阵、幺模矩阵和两类混合的情形。

特征多项式的不可约性与扩张根保证行列式非零。各列非零，所以每个允许的规则自动非擦除。可以逐层选择不同的列内排列，不要求词代换彼此交换。

## 动力系统和量词

写 $B_{s,m}=\sigma_s\cdots\sigma_{s+m-1}$，右端先作用，空块为恒等代换。记 $\mathcal{L}_s$ 为所有 $B_{s,m}(a)$ 的连续有限因子之集。Prism 的原系统为
$$X=\{x\in A^{\mathbb{Z}}:x[z,z+m)\in\mathcal{L}_0\ \forall z\in\mathbb{Z},\,m\geq0\},\quad (Tx)_i=x_{i+1}.$$
唯一性指任何移位不变概率都等于上述测度 $\mu$。谱结论指 $g\mapsto g\circ T$ 的特征向量在复 $L^2(X,\mu)$ 中的线性包稠密。

证明先对整个矩阵族选择同一组长度、频率、偏差常数、整数位移池和深度上界。随后任取指令和起点，只需找一个实际切口，让池内全部正长重叠同时命中。有限表允许把平稳重合转回这个切口。再用精确的整数返回把命中转成字母匹配，调用 Prism 的谱论结论。

> Twin.commuting_pair · Twin.finite_family · Twin.pair · Twin.uniform_all
> Price.Directive.language · Price.Directive.space · Price.PureSystem

---

# 公共 Perron 数据与有理中心化子

## 正性与共同方向

固定一个生成元 $M$，记其 Perron 根为 $\beta$。取正左特征向量 $\ell$ 与右特征向量 $f$，令 $\sum_i f_i=1$，$\rho=\ell f$。Prism 的单矩阵结论给出 $\rho>0$ 和各列在投影 $\pi x=x-(\sum_i x_i)f$ 下的绝对可和误差。由此逐列得到
$$\rho\beta^{-m}M^m x\longrightarrow(\ell x)f.$$
事实上 $y=M^m e_j$ 满足 $\rho y=\rho\pi y+(\beta^m\ell_j-\ell\pi y)f$。极限先给出 $f\geq0$，由归一化及某个严格正的幂得 $f>0$。

设另一生成元 $N$ 的 Perron 数据为 $\gamma,g$，其中 $g$ 的坐标和也为一。令 $N$ 与上式交换再取极限，得 $(\ell Nx)f=(\ell x)Nf$。代入 $x=g$，因 $\ell g>0$ 得 $Nf=\gamma f$。再取任意 $x$，得 $\ell N=\gamma\ell$。将 $N$ 自己的归一化极限作用于 $f$，再比较坐标和，得 $g=f$。这对全部生成元成立。

## 中心化子

令 $M$ 在 $\mathbb{Q}^d$ 上作用，任取 $v\ne0$。次数小于 $d$ 的多项式到 $\mathbb{Q}^d$ 的线性映射 $p\mapsto p(M)v$ 是单射。否则非零核元 $p$ 与不可约的 $\chi_M$ 互素，贝祖等式和 Cayley–Hamilton 定理会给出 $v=0$。比较维数可知映射满射。取 $p$ 使 $Nv=p(M)v$。每个 $w=q(M)v$ 都满足
$$Nw=q(M)Nv=q(M)p(M)v=p(M)w.$$
故交换矩阵均属于 $\mathbb{Q}[M]$，反向包含由多项式运算立即成立。此代数同构于 $\mathbb{Q}(\beta)$。下一页给出域次数的直接证明，Lean 主链只需要已证的共同扩张向量。中心化子结论另有独立的形式化证明。

> Twin.scaled_limit · Twin.intertwine · Twin.shared_eig · Twin.shared_push
> Twin.same_freq · PowersMix.centralizer · PowersMix.centralizer_int

---

# 为什么混合块仍不可约

## 乘积决定两个扩张根

设两个 $d$ 阶有理矩阵的特征多项式均不可约 Pisot，且在同一条直线上分别以 $x,y>1$ 伸长。其矩阵乘积在该线上以 $xy$ 伸长，故 $K=\mathbb{Q}(xy)$ 的次数至多为 $d$。在 $K(x)$ 中也有 $y=xy/x$。

任一固定 $K$ 的复嵌入 $\varphi$ 若改变 $x$，则 $|\varphi(x)|<1$。同时 $|\varphi(y)|\leq y$，因而
$$xy=|\varphi(x)\varphi(y)|<xy,$$
矛盾。由于特征为零，$x$ 在 $K$ 上的最小多项式可分，其每个根都给出这样的嵌入，所以次数为一。交换两因子也得 $y\in K$。二者在有理数域上的次数都是 $d$，于是
$$\mathbb{Q}(x)=K=\mathbb{Q}(y),\qquad [K:\mathbb{Q}]=d.$$
乘积矩阵的特征多项式由次数和首一性等于 $xy$ 的最小多项式。每个非恒等嵌入同时改变 $x,y$，二者的像都严格收缩。由归纳推得任意非空实际块均不可约 Pisot。

## 本原性和实际层级

记 $T_{s,m}=M(B_{s,m})$，$\lambda_{s,m}=\prod_{h=0}^{m-1}\beta_{j(s+h)}$。有 $T_{s,m}f=\lambda_{s,m}f$ 和 $\ell T_{s,m}=\lambda_{s,m}\ell$。仅在计算矩阵积时按生成元分组。每个生成元的充分高次幂均逐项正，且其余因子的积非负而无零列。所以只要某种矩阵出现足够多次，整个积就严格正。有限性给出统一的层数阈值，将任一非空块重复足够多次也就证明其本原性。

整个过程中 $B_{s,m+p}=B_{s,m}B_{s+m,p}$ 的次序保持不变。把不可约性、本原性及正长度交给平稳定理时，使用的代换正是这个真实块。

> PowersMix.product · Twin.Bank.rate_pisot · Twin.Bank.of_support
> Twin.Bank.primB · Twin.Bank.pisotB · Twin.Frame.lens · Twin.incB

---

# 一致横向衰减与合法因子的偏差

## 有限个可和序列的卷积

写 $E(X)=\pi X$，$a(X)=\sum_{ij}|E(X)_{ij}|$。对所有允许的乘积，$Xf$ 与 $f$ 共线，故 $\pi Xf=0$。于是
$$E(XY)=E(X)E(Y),\qquad a(XY)\leq a(X)a(Y).$$
每个生成元的 $V_j(t)=a(M_j^t)$ 都可和。这一步使用每个生成元在所有横向方向上严格收缩。具体地，不可约性保证根互异，非 Perron 特征线在迭代下几何衰减，Perron 项被 $\pi$ 消去。Lean 复用了单矩阵列误差的绝对可和定理，由公共频率把所有投影统一起来。

在空指标集取 $U(0)=a(I)$，其他项为零。若 $U$ 已控制某指标集内任意长度为 $m$ 的积，加入指标 $j$ 后改用
$$U'(m)=\sum_{t=0}^{m}V_j(t)U(m-t).$$
在矩阵积中提出 $t$ 个 $M_j$，对应的一项即为上界。非负可和序列的卷积仍可和。有限次归纳得到 $a(T_{s,m})\leq U(m)$。再取 $k>0$ 使 $U(k)\leq1/2$，分块即得 $a(T_{s,kq+r})\leq 2^{-q}U(r)$，其中可取 $0\leq r<k$。

## 切割真实的词

令 $P(u)$ 为计数列，$K$ 为所有列和的上界。合法因子在一层展开中可切成左右残段和完整的中段。即使只落于一张字母像中，也可取空中段。每个残段最多 $K$ 个字母，在向外展开 $t$ 层后，其投影各坐标绝对值至多 $KU(t)$。递归处理完整中段，最深处至多剩一个字母。故对全部尾部和合法因子有
$$\Vert\pi P(u)\Vert_\infty\leq D,\qquad |H(P(u))-\rho\,\mathrm{length}(u)|\leq LD,$$
其中 $H(z)=\ell z$，$L=\sum_i\ell_i$，$D$ 可取不小于 $(2K+1)\sum_t U(t)$ 及单矩阵模型原偏差界的常数。

> Twin.err_mul · Twin.mass_mul · Twin.Bank.bound_on · Twin.Frame.geometric
> Twin.Bank.uniform_discrepancy_of_summable · Twin.Bank.frame · Twin.Frame.error

---

# 有限整数位移池与统一重合

## 长块上的封闭性

状态 $(i,j,z)$ 的位移用 $z\in\mathbb{Z}^A$ 编码。只要求区间 $[0,\ell_i]$ 和 $[H(z),H(z)+\ell_j]$ 有正长度交集。取
$$\mathcal{P}=\{z\in\mathbb{Z}^A: |H(z)|\leq L,\quad \Vert\pi z\Vert_\infty\leq 1+2D\}.$$
由 $H(z)=H(\pi z)+\rho\sum_i z_i$，先界定分量和，再界定各整数坐标，故池有限。由上一页的统一界可取 $k\geq1$，使 $m\geq k$ 时对任意起点 $s$、指令 $\sigma$ 和 $z\in\mathcal{P}$ 都有 $\Vert\pi T_{s,m}z\Vert_\infty\leq1$。

若 $V=B_{s,m}$ 且 $V(i)=x i' r$、$V(j)=y j' t$，则子状态为
$$(i',j',z'),\qquad z'=T_{s,m}z+P(y)-P(x).$$
命中指有这样的切口使 $i'=j'$ 且 $z'=0$。子区间有正长相交则父区间也有正长相交。对于 $m\geq k$，子区间正长相交蕴含 $|H(z')|\leq L$，两个前缀各贡献至多 $D$ 的偏差，故 $z'\in\mathcal{P}$。

## 消去临时重复

表 $W_p$ 记录 $B_{s,p}$ 在 $A^2\times\mathcal{P}$ 上的全部命中真假。令 $r=2^{d^2|\mathcal{P}|}$。在 $0,k,\ldots,rk$ 中取 $W_p=W_{p+m}$，$m\geq k$。记 $U=B_{s,p}$、$V=B_{s+p,m}$。对每个池内正长重叠，将 Prism 所用的平稳重合定理应用于本原不可约 Pisot 的真实代换 $V$，给出某个 $V^b$ 命中。此处调用的正是 PaperLib 中的存在共同后代定理。

归纳证明池内凡被 $V^b$ 命中的状态均被 $U$ 命中。若 $b=0$，原状态已重合，$U$ 非擦除。若 $b>0$，剥去先作用的一次 $V$，子状态被 $V^{b-1}$ 命中，故它有正长相交且仍在池内。归纳得 $U$ 命中子状态，拼回真实切口便得 $UV$ 命中原状态。两表相同，故 $U$ 已命中。于是 $p\leq rk$ 同时适用于全部所需状态，原指令无需重复任何块。

> Twin.Frame.control · Twin.Frame.pool_child · Twin.Frame.periodic
> Twin.Frame.pump · Twin.Frame.uniform · Twin.uniform_all

---

# 截取尺度与精确的 Bohr 返回

## 单步伸长率控制超量

令 $N_0=rk$ 为统一深度上界，$K_0=2L/\min_i\ell_i$，$b_+=\max_j\beta_j$。给定正整数 $R$，取最小的 $l$ 使 $\lambda_{0,l}>RK_0$。由于 $\min_j\beta_j>1$，这个切口存在且 $l>0$。在起点 $l$ 选择上一页的 $p\leq N_0$。令 $c=\lambda_{0,l+p}$、$T_*=T_{0,l+p}$，则
$$c=\lambda_{0,l-1}\lambda_{l-1,p+1}\leq RK_0 b_+^{N_0+1}.$$
又由 $H(P(u))\leq L|u|$，每个 $B_{0,l}(i)$ 至少有 $2R$ 个字母。固定整数 $C>1$ 使 $C\rho\geq2(K_0b_+^{N_0+1}L+LD+2)$。取 $W=CR$，则 $W\rho\geq2(cL+LD+2)$。这里 $C$ 先于指令选取。

## 从环面返回到整数等式

对非负整数 $k$，要求 $k c^{-1}f$ 各坐标模一后充分接近零。这给出零的 Bohr 邻域。取最近整数向量 $v$，记 $e=v-kc^{-1}f$。因 $T_* f=cf$，有 $T_*e=T_*v-kf$ 和 $\pi e=\pi v$。由连续性可令
$$\left|\sum_i(T_*e)_i\right|<1,\qquad \Vert\pi e\Vert_\infty<1,\qquad |H(T_*e)|<1.$$
第一个式子左边是整数的绝对值。由此得到
$$\sum_i(T_*v)_i=k,\qquad \Vert\pi v\Vert_\infty\leq1,\qquad |cH(v)-k\rho|\leq1.$$
精确等式不要求整矩阵的逆保持整数。邻域可以依赖本次所选的实际块。对其中的每个返回时间，同一个向量 $v$ 可用于所有随后选取的词和窗口。

> Twin.Bank.bracket · Twin.Frame.scales · Twin.Bank.rate_add
> Nonunit.near_round · Twin.Frame.Return · Twin.Frame.near

---

# 从物理位置到字母位置

## 池覆盖实际比较的两处切口

在 $u\in\mathcal{L}_{l+p}$ 的展开词 $B_{0,l+p}(u)$ 中，设从位置 $b$ 开始可容纳 $k+W$ 个字母。置 $t=b\rho+cL+LD+2$。展开词的高度至少为 $(b+k+W)\rho-LD$，严格大于 $t+k\rho+1$。由上一页的高度误差及 $t>1$，两点 $t/c$ 与 $t/c+H(v)$ 均在 $[0,H(P(u)))$ 内。

用半开字母区间定位，记两处前缀及标签为 $x,i$ 和 $y,j$。将第二处平移 $-H(v)$ 后，两段含有同一个点，且该点严格位于各自右端之前，因而有正长相交。相对位移为
$$z=-v+P(y)-P(x).$$
于是 $|H(z)|\leq L$。前缀均合法，故 $\Vert\pi z\Vert_\infty\leq 1+2D$。这证明了谱论中实际调用的状态属于该池。这个有限表只处理整数计数向量编码的位移。

## 确定格块

设 $B_{l,p}$ 的命中切口前缀分别为 $e_1,e_2$，同标签为 $a$。由命中有 $P(e_1)=T_{l,p}z+P(e_2)$。继续施加 $B_{0,l}$ 后得到同一个长词 $V=B_{0,l}(a)$ 的两个副本。若它们的前缀为 $X,Y$，则
$$P(Y)-P(X)=T_{0,l}\left(T_{l,p}(P(y)-P(x))+P(e_2)-P(e_1)\right)=T_*v.$$
求和得 $|Y|=|X|+k$。第一份 $V$ 位于包含 $t$ 的父字母展开区间内，该区间长度至多 $cL$，故 $H(P(X))\geq t-cL$ 且 $H(P(XV))\leq t+cL$。由高度偏差得 $b\leq|X|$ 且 $|XV|\leq b+W$。

任一长度至少为 $k+CR$ 的合法词都能嵌入这样的展开，取 $b$ 为其起点。由于 $|V|\geq2R$，首份副本内能放下一个相对起点为 $jR$ 的完整格块，$j<C$。对应格块逐字相同，恰右移 $k$。这正是 Prism 的 Gaps 条件。

> Twin.Frame.cover · Twin.Frame.placement · Twin.Frame.length_match
> Twin.Frame.push_cut · Twin.Frame.gaps · Twin.family_gaps

---

# 唯一不变概率与纯离散谱

## 语言与轨道

若一个词出现于 $B_{s,m}(a)$，起点 $s+m$ 后充分长的块的每个字母像都含 $a$。所以起点 $s$ 的每个充分深的字母像都含该词。统一正性阈值及 $d\geq2$ 又保证各像长度趋于无穷。长字母像居中截取，利用紧致性得到双向合法点。

固定一个深度，使每个字母像含给定词。任意足够长的合法因子可置于更深的像内，切去左右不完整部分，至少剩一个完整的该深度字母像。于是每个合法词在任一双向点中有界间隔出现。所有正向轨道稠密。这是由矩阵性质推出的语言一致复现，并未假设指令序列复现。

## 复用 Prism 的谱论定理

上页的 Gaps 给出每个比较窗口内的完整匹配格块。对双向点逐坐标使用它便得到 Chunks。每次把一个窗口分成 $C$ 个等长格块，至少一个完全匹配。对余下格块迭代，取有限多个 Bohr 邻域之交，可把失配比例降至 $((C-1)/C)^q$。紧致性将有限坐标的失配界转为连续函数的平均返回条件 Mean。

Prism 的 Mean.pure 适用于非空紧致、可度量且每条正向轨道稠密的系统。连续映射存在不变概率。平均返回与 Bohr 返回集合的有界间隔使两重轨道平均的振幅任意小，故任意两个不变概率在所有连续实函数上的积分相同。对连续复函数，平均返回还给出 $L^2$ 返回。用有限维环面上集中于返回邻域的权函数作平均，再以三角多项式逼近权函数，即得特征向量张成空间的闭包包含连续函数。由稠密性得到纯离散谱。

对编号字母表可直接用 Gaps.mean。一般有限字母表先用双射编号，重标保矩阵乘法、特征多项式和词的切口。将编号系统的匹配格块逐坐标拉回，在原系统应用同一个 Chunks 至 Mean 的推论和 Mean.pure，得到定理。

> Twin.Bank.nonempty · Twin.Bank.minimal · Twin.Bank.pure · Twin.finite_family
> Nonunit.Gaps.mean · Nonunit.Chunks.sparse · Nonunit.Sparse.mean · Nonunit.Mean.pure

---

# 正例、退化例与收缩的边界

## 一个没有共同底矩阵的例子

按行给出 $M$ 的两行 $(3,1),(1,1)$，$N$ 的两行 $(9,4),(4,1)$。有 $N=M^2-I$，故二者交换。行列式为 $2,-7$。若 $D$ 的两个正幂给出它们，则 $\det D$ 整除 $2$ 和 $7$，只能为单位，矛盾。两个矩阵均正，其特征多项式及根为
$$X^2-4X+2\ \longmapsto\ 2\pm\sqrt{2},\qquad X^2-10X-7\ \longmapsto\ 5\pm4\sqrt{2}.$$
两式均不可约，两个小根的模均小于 $1$。列计数给出 $\sigma=(aaab,ab)$ 和 $\tau=(a^9b^4,a^4b)$。这两条词代换不交换。主定理覆盖每层所有 $8+3575=3583$ 条规则的任意序列。

## 有限回归的含义

取 $r=\sqrt{2}$，用 $H(x,y)=(1+r)x+y$ 和 $G(x,y)=(1-r)x+y$ 分别表示物理与横向坐标。只保留正长相交且 $|G(z)|\leq B$ 的整数状态。脚本在 $\mathbb{Z}[r]$ 中计算，逐条核对转移封闭，两个切口须来自同一规则。

指定两条规则时，$B=(9+11r)/2$ 的池有 $116$ 个状态，统一命中最小深度为 $6$。全部排列时，$B=(21+19r)/2$ 的池有 $228$ 个状态，最小深度为 $9$。深度所指为各自整池的最坏界，未断言最坏状态必由合法词实现。证书及池覆盖推导见随包的回归说明。一般谱证明独立于计算。

## 退化与反面检查

取 $N=M$ 得共同矩阵结论。取 $N=M^2$ 时，$M^q>0$ 蕴含 $(M^2)^q>0$，由幂不可约定理及谱映射知平方仍为不可约 Pisot，故得有界两幂结论，无需分解词。

若改取 $K=M+I$，则仍交换、同向且不可约，行列式为 $7$。但横向特征值为 $3-\sqrt{2}>1$，$G(K^m e_2)=(3-\sqrt{2})^m$ 发散。第 4 页的可和性已经失效。这个例子违反生成元的 Pisot 条件。

> Twin.Example.all_orders · Twin.Example.no_common_base · Twin.Example.switching
> Twin.Example.diagonal · Twin.Example.square · Twin.Negative.transverse
