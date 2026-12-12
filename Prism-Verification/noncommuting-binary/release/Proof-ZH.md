# 二字母非交换 S-adic Pisot 系统
## 定理与验收终点
设 $\mathcal{F}$ 是有限个逐项严格正的二阶整数矩阵。记 $m(D)$ 为两列和的最小值，并假设每个 $D\in\mathcal{F}$ 满足
$$0<|\det D|<m(D).$$
任取二字母代换序列 $\sigma$，仅要求每层的列计数矩阵属于 $\mathcal{F}$。每个像词的排列及矩阵切换顺序均任意。则 Prism 原定义的双向合法移位非空，存在唯一移位不变概率测度，并在该测度下具有纯离散谱。
这是 Drift.finite_family 的结论。原题双矩阵且行列式绝对值大于 1 的情形由 Drift.pair 直接给出。声明的终点为 Price.PureSystem (Price.Directive.shift σ 0)。主定理仅接受矩阵正性、非零行列式、列和界以及每层的关联矩阵归属。
## 约定与结论的含义
字母为 $0,1$。$B_{s,n}=\sigma_s\cdots\sigma_{s+n-1}$ 表示真实有序词代换，最左层最后作用。$P_{s,n}$ 为其列计数矩阵。以下所有矩阵积保留这个顺序。$\operatorname{pop}(u)$ 为词的整数计数列，$\mathbf{1}^Tx$ 为坐标和。
合法语言由某个 $B_{0,n}(a)$ 中的全部有限因子组成。系统由所有有限因子均合法的双向序列组成。采用的 space 和 shift 定义均未改写。
PureSystem 要求存在概率测度及其保测性，复数 $L^2$ 中 Koopman 特征向量的线性包稠密，并且任意其他不变概率均等于该测度。没有把重合、池覆盖、频率、PRICE 或谱结论添加到原始数据中。
本证明自然允许行列式为 $1$ 或 $-1$。全文不要求矩阵交换、共同左右 Perron 向量、指令复现、周期或共同底矩阵。几何共轭及铺砌不在本次结论范围内。
> Moving/Main.lean   Drift.finite_family · Drift.pair
> Price/Spectrum.lean   Price.PureSystem

---
# 一、有序混合块的 Pisot 性质
## 列和的乘积下界
代码中 Good 表示逐项正、行列式非零和 $|\det D|<m(D)$。若 $M,N$ 均满足 Good，则
$$\sum_i(MN)_{ij}=\sum_k\left(\sum_iM_{ik}\right)N_{kj}\geq m(M)\sum_kN_{kj}.$$
因此 $m(MN)\geq m(M)m(N)$。乘积逐项正、行列式非零，且
$$|\det(MN)|<m(M)m(N)\leq m(MN).$$
Good 对有序乘积封闭，任意非空混合积本原。
## 根的界与不可约性
写 $D$ 的四个条目为 $a,b,c,d$。令 $s=\sqrt{(a-d)^2+4bc}$，并置 $\lambda=(a+d+s)/2$、$\eta=(a+d-s)/2$。两根满足 $\lambda>a$、$\lambda+\eta=\operatorname{tr}D$、$\lambda\eta=\det D$，以及
$$(a+c-\lambda)b+(b+d-\lambda)(\lambda-a)=0.$$
若 $\lambda<m(D)$，左边两项皆严格正，矛盾。于是 $\lambda\geq m(D)>1$，并且 $0<|\eta|=|\det D|/\lambda<1$。所以 $\lambda$ 为 Perron 根。
首一整数二次多项式若在有理数域可约，其两根都是整数。这与 $0<|\eta|<1$ 矛盾。Lean 通过有理整数环的整闭性及二次式无有理根判据核实不可约性，再核对所有复根。
对 $P=D_1\cdots D_n$、$n\geq1$，上述结论给出
$$\lambda(P)\geq\prod_{t=1}^n m(D_t),\qquad |\eta(P)|\leq\prod_{t=1}^n\frac{|\det D_t|}{m(D_t)}<1.$$
这一步没有对真实词代换重新排序。每个生成元的严格列和界同时保证混合积的谱界，并将在下一页保证移动方向的绝对收缩。
> Moving/Pisot.lean   Drift.Good.mul · Drift.Good.pisot
> Moving/Pisot.lean   Drift.product_roots

---
# 二、移动频率与绝对收缩
## 兼容尾部向量的构造
记 $\Delta=\{f\in\mathbb{R}^2:f_i\geq0,\ \mathbf{1}^Tf=1\}$。逐项正性保证 $Dg$ 各坐标正，所以 $g\mapsto Dg/(\mathbf{1}^TDg)$ 将 $\Delta$ 映入自身。从任一终点向量反向归一化，得到满足前 $n$ 条兼容等式的序列。
这些序列在紧空间 $\Delta^{\mathbb{N}}$ 中形成非空递减闭集。取其交，得到 $f_s\in\Delta$ 及 $r_s>0$，满足
$$D_sf_{s+1}=r_sf_s,\qquad P_{s,n}f_{s+n}=r_{s,n}f_s,\qquad r_{s,n}>0.$$
求坐标和即得 $r_{s,n}=\mathbf{1}^TP_{s,n}f_{s+n}$，因此得到题目要求的归一化公式。此处先构造兼容向量。合法长词的频率由后续统一偏差解释。
## 行列式恒等式
定义 $\pi_fx=x-(\mathbf{1}^Tx)f$。在二维中，$\pi_fx$ 的两个坐标分别为 $W(x,f)$ 及其相反数，其中 $W(x,f)=x_0f_1-x_1f_0$。若 $Dg=rf$，则
$$rW(Dz,f)=W(Dz,Dg)=\det(D)W(z,g).$$
设所有像长至多 $K$，并取 $q=\max_{D\in\mathcal{F}}|\det D|/m(D)<1$。由 $r=\sum_j(\sum_iD_{ij})g_j$ 得 $|\det D|\leq qr$。于是对每个整数向量及每个坐标，
$$|(\pi_{f_s}P_{s,n}z)_i|\leq q^n|(\pi_{f_{s+n}}z)_i|.$$
这是原计数尺度上的绝对误差界。没有除以块的 Perron 伸长率。全部横向方向收缩在二字母时归结为这一维行列式恒等式。有限性提供共同的 $q<1$ 和有限的 $K$。
> Moving/Frequencies.lean   Drift.frequencies
> Moving/Transport.lean   Drift.decay_one · Drift.decay

---
# 三、统一偏差与有限整数池
## 任意合法因子的偏差
单字母像满足 $|\pi_{f_s}\operatorname{pop}(B_{s,n}(a))|_\infty\leq q^n$。剥去一层时，一个合法因子分成两个长度至多 $K$ 的边界词与较深层因子的完整展开。将各层边界误差相加，得到
$$|\pi_{f_s}\operatorname{pop}(u)|_\infty\leq H,\qquad H=(2K+1)\sum_{n\geq0}q^n.$$
界对全部指令、尾部及合法词统一。因像长增长，除以词长即可将 $f_s$ 识别为频率。
逐项正性还给出 $f_s(i)\leq Kf_s(j)$。确实，$D_{ik}\leq K$、$D_{jk}\geq1$，逐项乘以 $f_{s+1}(k)$ 并求和，再除以同一个 $r_s>0$。
## 整数池与封闭性
称整数向量 $z$ 满足符号条件，如果至少一个坐标非正，且至少一个坐标非负。若 $|\pi_{f_s}z|_\infty\leq1+2H$，利用上述频率比界可得
$$|z_i|\leq R_0,\qquad R_0=(1+2H)(1+K).$$
证明时写 $S=\mathbf{1}^Tz$。若 $S\geq0$，选非正坐标控制 $Sf_s$。若 $S\leq0$，选非负坐标控制 $-Sf_s$。最后用 $z=\pi_{f_s}z+Sf_s$。
固定有限池 $\mathcal{P}=\{z\in\mathbb{Z}^2:|z_i|\leq R_0\}$。若 $x,y$ 是同一尾部的合法词，$|\pi_{f_s}v|_\infty\leq1$，且 $z=v+\operatorname{pop}(y)-\operatorname{pop}(x)$ 满足符号条件，则 $z\in\mathcal{P}$。
真实正长重叠和任何真实命中均强制这个符号条件，下一页会证明。因此该池覆盖放置步骤使用的位移，也覆盖重合归纳中使用的后代。全程位移均为整数计数向量。
> Moving/Balance.lean   Drift.discrepancy
> Moving/Pool.lean   Drift.box · Drift.child · Drift.finite_pool

---
# 四、改变长度时保住正重叠
## 真实词长定义的重叠
令 $w_T(v)=\mathbf{1}^TTv$，其中 $T$ 是此前真实块的计数矩阵。标号 $i,j$ 与位移 $z$ 的两个父区间正长相交，恰等价于
$$w_T(e_i-z)>0,\qquad w_T(z+e_j)>0.$$
这就是 Cross。因 $T$ 非负，第一式强制 $z$ 某个坐标非正，第二式强制某个坐标非负。因此得到上一页所用的符号条件。
同样，若某个实际代换命中，则两侧真前缀 $x,y$ 满足 $\operatorname{pop}(x)=Tz+\operatorname{pop}(y)$。求和后可见两个父区间确实相交，故命中也强制符号条件。
## 严格小于一与整数性
设 $v\in\mathbb{Z}^2$、$f\in\Delta$、$|\pi_fv|_\infty<1$，且 $v$ 有一个严格正坐标。记 $S=\mathbf{1}^Tv$。若 $S<0$，该正坐标的投影至少为 1，矛盾。所以 $S\geq0$。若还有负坐标，其投影至多为 $-1$，仍矛盾。因此 $v$ 逐坐标非负且非零。
设 $U$ 非负，$V$ 是待临时周期化的正块。若
$$w_{UV}(x)>0,\qquad |\pi_fVx|_\infty<1,$$
则 $Vx$ 至少有一正坐标，因而逐项非负且非零。对 $V$ 的任意正左 Perron 向量 $\ell$ 及根 $\beta>0$，有
$$\beta\,\ell x=\ell Vx>0.$$
对 $x=e_i-z$ 和 $x=z+e_j$ 分别应用，即把真实长度 $w_{UV}$ 下的正重叠传至 $\ell$ 下。此处的 $\ell$ 仅属于临时周期块 $V$。
旧 Twin.shared_push、Frame.lens 所依赖的共同左 Perron 向量在本题无法沿用。这里明确改写重叠接口，以实际长度和端点整数符号完成传递。
> Moving/Signs.lean   Drift.clear_sign · Drift.transfer
> Moving/Signs.lean   Drift.cross_signs · Drift.hit_signs

---
# 五、两张相同命中表给出统一重合
## 同时控制位移与两端点
对 $z\in\mathcal{P}$，有 $|\pi_fz|_\infty\leq3R_0$。对 $e_i-z$、$z+e_j$ 的界为 $1+3R_0$。选 $k\geq1$，使 $q^m(1+3R_0)<1$ 对一切 $m\geq k$ 成立。绝对收缩保证任意尾部的长度至少 $k$ 的块都把这三类向量的投影压到严格小于 1。
固定起点 $s$。在切口 $p$，记录每个 $(i,j,z)\in\{0,1\}^2\times\mathcal{P}$ 是否被真实块 $B_{s,p}$ 命中，得到有限布尔表。设表的总数为 $r$。在 $0,k,\ldots,rk$ 中有两张表相同，记较早切口为 $p$，较晚切口为 $p+m$，其中 $m\geq k$。
## 在较晚切口应用
令 $V=P_{s+p,m}$、$U=P_{0,s+p}$。从较晚切口的真实正重叠出发，上一页的传递引理给出 $V$ 的 Perron 长度下的正重叠。$V$ 本原且不可约 Pisot，故既有平稳重合定理给出某个实际词代换 $B_{s+p,m}$ 的有限次迭代命中。
把该周期命中推回原指令。按周期迭代次数归纳。零次命中意味着标号相同且位移为零，因原块非擦除，已被 $B_{s,p}$ 命中。归纳步剥出真实块 $B_{s+p,m}$ 的两个前缀 $x,y$，子位移为
$$z'=Vz+\operatorname{pop}(y)-\operatorname{pop}(x).$$
收缩给出 $|\pi_{f_{s+p}}Vz|_\infty<1$。周期后续的实际命中给出 $z'$ 的符号条件。前缀偏差及有限池引理遂得 $z'\in\mathcal{P}$。归纳假设给出原块 $B_{s,p}$ 对子状态的命中，真实切口拼接给出 $B_{s,p+m}$ 对父状态的命中。两表相同，又得到 $B_{s,p}$ 的命中。
最终再次使用表相同，较晚切口命中该切口全部池内真实正重叠。统一上界 $N=rk$ 只依赖 $K,q$。该论证没有将周期成功当作一般指令的极限。
> Moving/Uniform.lean   Drift.pump · Drift.uniform
> Moving/Periodic.lean   Drift.periodic

---
# 六、Bohr 返回给出精确整数长度
## 同时控制投影与坐标和
固定一个实际切口 $m$，记 $P=P_{0,m}$。兼容向量给出 $Pf_m=rf_0$，其中 $r>0$。令 $a=r^{-1}f_m$，于是 $Pa=f_0$。考虑误差 $e$ 的零邻域
$$|\mathbf{1}^TPe|<1,\qquad |\pi_{f_m}e|_\infty<1.$$
这些表达式连续且在零处消失。将 $a$ 的两个坐标投到 $\mathbb{R}/\mathbb{Z}$，复用 Nonunit.near_round，得到一个 Bohr 零邻域。在其中每个非负整数返回时间 $k$ 上，可找到 $v\in\mathbb{Z}^2$，使 $e=v-ka$ 满足上述不等式。
由 $Pa=f_0$ 且 $\mathbf{1}^Tf_0=1$，第一式变成
$$|\mathbf{1}^TPv-k|<1.$$
括号中的量为整数，只能为零。另一方面 $\pi_{f_m}a=0$，所以第二式直接约束 $v$。最终得到
$$\mathbf{1}^TPv=k,\qquad |\pi_{f_m}v|_\infty\leq1.$$
这正是 Drift.Return 的定义。Drift.near 证明该性质含有一个 Bohr 零邻域。邻域可依赖指令及切口，统一重合深度及后面的窗口常数均不依赖它。
## 与非幺模条件的关系
没有要求 $P^{-1}$ 将整数向量映到整数向量。取整作用在实向量 $ka$ 上，随后用整数误差严格小于 1 得到精确等式。由此保留了非幺模情形，也解释了主定理无需排除幺模生成元。
旧共同长度模型还控制物理高度误差。本次后续放置全用真实整数位置，只需上述两个条件。返回向量的构造本身没有假设已存在重合或匹配词。
> Moving/Returns.lean   Drift.Return · Drift.near
> Moving/Normalize.lean   Drift.between_block

---
# 七、两个实际位置与精确匹配
## 在原词中选择父字母
给定 $l$，取统一重合定理在起点 $l$ 提供的成功切口 $p$，令 $T=P_{0,l+p}$，并取该切口的返回向量 $v$，满足 $w_T(v)=k$。设 $u$ 是尾部合法词，$U=B_{0,l+p}(u)$。取窗口起点 $b$ 及整数宽度 $W$，假设
$$2|B_{0,l+p}(i)|\leq W\quad(i=0,1),\qquad b+k+W\leq |U|.$$
在实际整数位置 $b+\lfloor W/2\rfloor$ 和 $b+\lfloor W/2\rfloor+k$，分别找到覆盖该位置的父字母，写 $u=xir=yjt$。令
$$z=-v+\operatorname{pop}(y)-\operatorname{pop}(x).$$
两个覆盖不等式及 $w_T(v)=k$ 给出 $w_T(e_i-z)>0$、$w_T(z+e_j)>0$。前缀合法性、返回投影界和符号条件保证 $z\in\mathcal{P}$。
## 命中等式变为词长等式
统一重合给出 $B_{l,p}(i)=eah$、$B_{l,p}(j)=fa h'$，并且
$$\operatorname{pop}(e)=P_{l,p}z+\operatorname{pop}(f).$$
定义两个底层前缀 $X=B_{0,l}(B_{l,p}(x)e)$、$Y=B_{0,l}(B_{l,p}(y)f)$。保留实际词序展开，再用计数线性性及上式得到
$$\operatorname{pop}(Y)-\operatorname{pop}(X)=P_{0,l+p}v.$$
求坐标和，遂有 $|Y|=|X|+k$。两处后续均出现完全相同的词 $B_{0,l}(a)$，所以对应整数位置上的字母逐一相同。
父字母长度至多 $W/2$，两个覆盖位置的选择保证第一处整个匹配词落在 $[b,b+W]$ 内。这一步同时控制窗口边界和精确位移。源码中 length_match 单独验证整数等式，placement 负责真实有序词的拼接。
> Moving/Placement.lean   Drift.length_match
> Moving/Placement.lean   Drift.placement

---
# 八、首过尺度与谱论闭合
## 实际词长控制超量
给定 $R\geq1$，取最小层 $l$，使所有 $|B_{0,l}(i)|\geq2R$。逐项正性使长度至少逐层翻倍，所以此层存在。任一固定层，两种字母像长的比至多 $K$。在首次超过尺度的前一层，至少一个像长小于 $2R$，从而全部像长至多 $2KR$。
每增一层，最大像长至多乘以 $K$。若 $p\leq N$，就得到一个仅依赖 $K,N$ 的整数 $C>1$，使
$$|B_{0,l}(i)|\geq2R,\qquad 2|B_{0,l+p}(i)|\leq CR.$$
源码可取 $C=2K^{N+1}(2K)+2$。这直接使用实际词层数和有界像长，处理首次越过目标尺度的超量。
## 接入 Gaps
在尾部 $l$ 选择第五节的 $p\leq N$，在切口 $l+p$ 选择第六节的 Bohr 返回。第七节在每个宽度 $CR$ 的窗口内给出长度至少 $2R$ 的两个相同副本，位置相差恰为 $k$。
给定合法词及其在更深块中的出现，取第一个副本起点之后的下一个 $R$ 格点。长度至少 $2R$ 保证整段 $R$ 格块仍在副本内，另一个格块恰好相距 $k$。于是得到 Nonunit.Gaps 原定义要求的某个 $j<C$ 及全部 $t<R$ 上的字母相等。
## 非空、极小及唯一遍历
正性使任一层的每个字母出现于下一层每个像中。故任何合法因子最终出现于所有更深字母像。固定一个足够深层，再用该层有限的最大像长，得语言一致复现。长度增长和双向序列空间的紧性给出非空性。由一致复现得到双向合法移位的极小性。
至此原样调用 Nonunit.Gaps.mean 与 Nonunit.Mean.pure，后者结合连续性及极小性，直接给出 Price.PureSystem。该终点的唯一性遍及全部不变概率测度。
> Moving/Scale.lean   Drift.Bounds.scales
> Moving/Gaps.lean   Drift.gaps · Drift.Bounds.pure

---
# 九、首例与反面检验
## 全部像词与切换
原题首例为 $M=((2,2),(1,2))$、$N=((3,3),(1,2))$，均按行显示。行列式为 $2,3$，最小列和为 $3,4$，并且
$MN=((8,10),(5,7)),\qquad NM=((9,12),(4,6)).$
两矩阵不交换，且交换子的行列式为 1，所以不存在共同非零左右特征向量。主定理覆盖所有像词顺序。两矩阵分别有 $18$ 与 $40$ 条二字母规则，合计 $58$ 条，可逐层任意选择。
Drift.Example.all_orders 直接调用 Drift.pair。switching 专门处理 $(aab,aabb)$ 与 $(aaab,aaabb)$。计数、行列式、列和及两种矩阵积均在 Lean 中核实。
## 精确有限回归的范围
独立 Python 程序用整数与有理数，分类真实长度比 $r\in[1,3/2]$ 以及池 $|x-2y|\leq37$。它核实全部严格端点、开区间及真实有序子状态。指定两条规则的整池最小统一深度为 6，全部 58 条规则为 8。两条下界见证直接展开原词核实。
这些深度只针对该回归池。一般定理由上一页闭合的 Lean 证明给出，Lean 不调用回归程序，也不以这两个深度作为统一常数。回归的完整定义及证明范围见 regression/README.zh.md。
## 逐步 Pisot 不够
$C=((1,1),(1,4))$ 与 $D=((5,1),(1,1))$ 各自不可约 Pisot。但 $CD=((6,2),(9,5))$ 的较小特征根为 $(11-\sqrt{73})/2>1$。它们最小列和皆为 2，行列式为 3 与 4，均违反原假设。
Lean 的 Negative 声明核实上述性质。该例反驳逐生成元 Pisot 自动给出混合收缩的说法。它没有证明任何相应移位的谱非离散。
> Moving/Examples.lean   Drift.Example.all_orders
> Moving/Examples.lean   Drift.Negative.not_pisot_product
