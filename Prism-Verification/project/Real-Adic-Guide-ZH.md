# 共同矩阵 S-adic Pisot 系统的实数–\(p\) 进几何共轭与铺砌

**Lean 4 形式化定理与审读指南　·　2026 年 12 月 11 日**

## 1　命题

设 \(d\ge2\)，\(\mathcal A=\{0,\ldots,d-1\}\)。任取无限序列 \(\boldsymbol\sigma=(\sigma_0,\sigma_1,\ldots)\)，其中每个代换 \(\sigma_n\) 的关联矩阵都等于 \(M\)，约定 \(M_{ij}=|\sigma_n(j)|_i\)。要求

- 某个正幂 \(M^k\) 每个元素都严格为正。
- \(\chi_M\) 在 \(\mathbb Q\) 上不可约，有实根 \(\beta>1\)，其余复根的模都严格小于 \(1\)。

令 \(X_{\boldsymbol\sigma}\) 为所有有限窗口都出现在某个 \(\sigma_0\cdots\sigma_{m-1}(a)\) 内的双向序列空间，单向版本记为 \(X_{\boldsymbol\sigma}^+\)。指令顺序任意。矩阵的非奇异性由假设推出，无须附加幺模、回归、重合、可识别性或铺砌假设。

**定理。** 两个移位各自有唯一不变概率，都在不变满测集上与下文给出的紧交换群平移测度共轭。由合法前缀定义的字母瓦片沿零和整数格的对角嵌入平移，在混合空间中构成局部有限、处处覆盖、内部两两不交、几乎处处重数一的铺砌。每块瓦片紧致，内部非空，是内部的闭包，边界的 Haar 测度为零。

Lean 完整入口是 `Prism.full`。`Adic/Full.lean` 中的 `Frame.TileExchange` 继承 `Prism.explicit_real_padic` 给出的几何结论。`Adic/Coordinates.lean` 中的 `Frame.Explicit` 继承 `Adic/Theorem.lean` 中的 `Frame.Result`。存在量词同时给出一组坐标及所用的指令序列与输入序列的相等证明。结论字段与公理审计见 `verification/axioms.log` 和 `verification/full-axioms.log`。

## 2　几何对象

记 \(f\) 为 \(Mf=\beta f\)、\(\sum_i f_i=1\) 的频率向量，取

\[
H=\{v\in\mathbb R^d:\textstyle\sum_i v_i=0\},\quad
L=H\cap\mathbb Z^d,\quad
B_p=\bigcap_{m\ge0}M^m\mathbb Z_p^d.
\]

混合空间与平移格为

\[
D=\varprojlim_m\mathbb Z^d/M^m\mathbb Z^d
  \simeq \prod_{p\mid|\det M|}\mathbb Z_p^d/B_p,\quad
E=H\times D,\quad
\Delta L=\{(z,\iota z):z\in L\}.
\]

这里 \(\iota z\) 是 \(z\) 在各层的相容剩余类。对每个 \(p\)，Lean 使用 Mathlib 的 `PadicInt`，构造到相应分量的连续满同态，证明它具有商拓扑且核恰为 \(B_p\)。因此保留的是矩阵幂实际能区分的进坐标。幺模时素因子集合为空，\(D\) 退化成平凡群。

取 \(\mathbb T=\mathbb R/\mathbb Z\)，为 \(v\in\mathbb R^d\) 定义

\[
 \Phi(v)_m=M^{-m}v\bmod\mathbb Z^d,\qquad
 \delta=\Phi(f)=(\beta^{-m}f\bmod\mathbb Z^d)_{m\ge0}.
\]

Lean 将相位群实现成 \((\mathbb T^d)^{\mathbb N}\) 中由 \(\delta\) 生成的闭子群 \(K\)。第零层为零的子群是 \(D\)。逐层相等、层间相容和完备性均已证明。对于 \(v\in H\)，\(\Phi(v)\in K\)。以下映射满射且给出商拓扑

\[
 q:E\longrightarrow K,\qquad q(v,a)=a-\Phi(v),\qquad \ker q=\Delta L.
\]

于是 \(K\simeq E/\Delta L\)。符号移位对应平移 \(y\mapsto y+\delta\)。对任意字母 \(i\)，
\(q(e_i-f,\iota e_i)=\delta\)。这个约定固定了移位方向和实坐标的符号。

## 3　前缀、字母瓦片与逆编码

选取对齐基点 \(o\)，每一层都有一个超级字母的左端点位于该序列的零时刻。记 \(P_t\) 为 \(o_{[0,t)}\) 的字母计数向量。构造连续映射 \(G:X_{\boldsymbol\sigma}\to E\)，使

\[
G(T^t o)=(P_t-tf,\iota P_t),\qquad
G(Tx)=G(x)+(e_{x_0}-f,\iota e_{x_0}).
\]

故 \(\theta=q\circ G\) 满足 \(\theta(Tx)=\theta(x)+\delta\)。在第 \(i\) 块瓦片上，几何运动的平移向量已显式给定。瓦片有两个已证明相等的定义

\[
\mathcal R_i=G(\{x:x_0=i\})
 =\overline{\{(P_t-tf,\iota P_t):t\ge0,\ o_t=i\}}.
\]

铺砌族为 \(\mathcal R_i+\Delta z\)，其中 \(i\in\mathcal A,\ z\in L\)。标号包含字母和格平移，两种标号即使碰巧给出同一个集合，也会按两个重叠计数。

给定相位 \(y\)，对每个整数 \(k\) 读取包含 \(y+k\delta\) 的相位区域 \(q(\mathcal R_i)\) 的唯一字母。删去所有区域交叠及其整数时刻的平移，即得到不变满测集。在这个集合上编码与解码互逆，且保持相应的限制测度。形式化对象 `Price.PhaseCoding.MeasuredRealization` 中包括源测度、唯一性、投影保测、两侧满测性以及保测的共轭等价。对于单向系统，映射只依赖未来字母。

### 按字母频率确定体积

令 \(\mathcal R=\bigcup_i\mathcal R_i=G(X_{\boldsymbol\sigma})\)。`Domain.lean` 在 Mathlib 的 `IsAddFundamentalDomain` 定义下证明 \(\mathcal R\) 是格作用的可测基本域。选取满足 \(\lambda(\mathcal R)=1\) 的环境 Haar 测度。令 \(\nu=\lambda|_{\mathcal R}\)，令 \(\mu\) 为双向移位的不变概率。`Measure.lean` 验证

\[
G_*\mu=\nu,\quad q_*\nu=m_K,\quad
\operatorname{readout}_*\nu=\mu,
\]

其中 \(m_K\) 是相位群的 Haar 概率，`readout` 先取商相位再解码。两个合成各自几乎处处为恒等映射。函数 `rearrange` 在 \(\nu\) 几乎处处按所属字母瓦片作平移，保持 \(\nu\)，并与移位几乎处处交换。

实坐标 \(g=\operatorname{pr}_H G\) 满足
\(g_i(Tx)-g_i(x)=\mathbf{1}_{[i]}(x)-f_i\)。
两边对不变概率积分，并用上述保测结论，在 `Volume.lean` 得到

\[
\boxed{\lambda(\mathcal R_i)=\mu([i])=f_i.}
\]

这个体积归一化只给基本域赋总量 1，整个非紧环境空间的体积可以是无穷大。`volumeE` 表示用于零测陈述的默认 Haar 测度，`ambient` 表示上述固定比例的 Haar 测度。

## 4　证明的关键步骤

1. **构造连续相位。** 在 \(X\times K\) 中闭包化 \((T^t o,t\delta)\)。第零层由实前缀提升唯一确定。若基点存在另一相位 \(a\)，则所有纤维都能同时加入 \(ka\)。取第 \(m\) 层最短超级字母长度 \(R\)，所有该层长度至多 \(CR\)。用一对相邻超级字母和内部偏移量编码一个长度 \(R\) 的窗口及其对应前缀余数，最多有 \(d^2CR\) 种编码。另一方面，频率的整数线性无关性推出至少有 \(R+1\) 种窗口。因此 \(a_m\) 的阶有统一上界。各层相容且第零层消失的有限阶元素必为零。最小性把基点唯一性传到所有纤维。
2. **限制纤维复杂度。** 选一个覆盖目标窗口长度的代换层。用该层相位的近返回把同一纤维中的点同时逼近为基点的轨道点。高层前缀计数之差减去返回向量后，其 Perron 高度和横向投影同时落在固定的有界集合中。整数性使可能向量只有有限多个。结合相邻字母，这给出与相位、窗口长度均无关的代表词数上界。
3. **从成对一致到所有原像唯一。** 复用共同矩阵证明中的一致匹配引理，每个固定数目的相邻等长区间中有一个完整区间字母相同。迭代得到任意小的统一分歧比例。上一条中的有限代表数允许对整个纤维求和。再利用 Haar 平移不变性积分，推出相位区域两两交叠为零测集。这里需要统一代表数，单独比较每一对序列并不足够。
4. **从相位到铺砌。** 由 \(q\) 的核得到处处覆盖。利用 Haar 平移不变性和 Fubini 将相位满测集拉回环境空间，从而得到几乎处处唯一覆盖。同一商纤维中两个不同点的实坐标相距至少一。此分离性与紧致性推出局部有限性，并使相位原像唯一的瓦片点落在内部。稠密轨道再给出正则闭性及边界零测。
5. **分解进因子。** 伴随矩阵公式表明第 \(m\) 层群被 \(|\det M|^m\) 消去。有限层上用 Bézout 等式分解成素数幂分量，用紧致性取得相容分解。将整数向量映射连续延拓到各个 \(\mathbb Z_p^d\)，逐层证明核为 \(M^m\mathbb Z_p^d\)，再取交。

## 5　审读索引

| 需要检查的事项 | 对应模块和声明 |
| --- | --- |
| 完整定理与体积 | `Full.lean` 中的 `Prism.full`，`Volume.mass_formula`，`Measure.drawing_law` |
| 公开假设与结论 | `Coordinates.lean` 中的 `Prism.explicit_real_padic`，以及 `Theorem.lean` 中的 `Result` |
| 相位无有限阶歧义 | `Tower.no_torsion`，`Words.complexity`，`Graph.record`，`Phase.stabilizer` |
| 统一纤维界和零重叠 | `Offsets.representatives`，`Sparse.sparse`，`Coding.null` |
| 单双向共轭 | `Coding.realization`，`OneSide.realizationPlus`，`Price/CodeCore.lean` |
| 相位群与格 | `Plane.plane`，`Space.lattice`，`Space.remainder`，`Completion.complete` |
| 进分解和局部核 | `Product.splitPrimes`，`Padic.padic_onto`，`Kernel.kernel_exact`，`Coordinates.raw_lattice` |
| 覆盖、边界与局部有限 | `Tiling.cover`，`Tiling.tiles`，`Regular.boundary`，`Regular.regular`，`Regular.disjoint`，`Exchange.finite_labels` |

表中的“模块.声明”用于定位文件，前缀 `Adic/` 已省略。主要内部声明位于 `Prism.Frame` 命名空间。

## 6　范围与边界

非幺模测试固定 \(M=\left(\begin{smallmatrix}3&1\\1&1\end{smallmatrix}\right)\)，两条规则分别为 \(0\mapsto0001,\ 1\mapsto01\) 和 \(0\mapsto1000,\ 1\mapsto10\)。`Prism.determinant_two` 对任意布尔指令序列成立。其行列式为 2，唯一局部因子位于素数 2。

再取 \(M=\left(\begin{smallmatrix}7&1\\1&1\end{smallmatrix}\right)\)。两条规则分别为 \(0\mapsto0^71,\ 1\mapsto01\) 和 \(0\mapsto10^7,\ 1\mapsto10\)。特征多项式是 \(X^2-8X+6\)，根为 \(4\pm\sqrt{10}\)。`Prism.TwoPrimes.all_orders` 给出任意指令的结论，`two_places` 验证素因子集合恰为 \(\{2,3\}\)。一般引理 `Prism.Frame.infinite_component` 证明每个列出的局部分量都无穷。若某个分量平凡，则每个标准基向量乘上一个与 \(p\) 互素的数后都属于 \(M\mathbb Z^d\)，对这些列取行列式就会得到矛盾。

单字母情形必须单列。代换 \(a\mapsto a^m\) 的符号空间只有一个点，而 \(m>1\) 时第一层相位增量 \(1/m\bmod1\) 非零。`Prism.unary_obstruction` 证明即使只要求几乎处处相容也无法实现这个增量。

本结果针对共同矩阵的离散时间符号系统。共轭在不变满测集上成立。没有主张整个符号空间与群旋转全局拓扑共轭，也没有证明任意变矩阵情形、连续时间悬挂流的同类几何模型，或完整数域局部域中的另一种非紧铺砌。坐标公式是显式的，Lean 中对基点和延拓的选取允许经典选择。

## 7　复核方式

下载源码包后，在项目根目录运行 `python3 scripts/check_evidence.py` 即可检查记录、文件哈希、导入依赖和公理列表。重建与重新回放的命令见 `README.md`。要单独审读主结论，可以在 Lean 中载入

```lean
import Adic.Full
#check Prism.full
#print Prism.Frame.TileExchange
#print Prism.Frame.Explicit
#print Prism.Frame.Result
#print axioms Prism.full
```

本轮在 macOS 上使用 Lean 4.36.0，将新增模块按警告视为错误的模式编译。231 个既有依赖模块沿用先前构建结果，源文件及编译对象的哈希均已核对。本轮没有从零重编全部依赖。三份审计共覆盖 19 项声明，只依赖 `propext`、`Classical.choice`、`Quot.sound` 中的公理。使用交付配置重新运行审计，三份输出均与原件逐字节相同。

坐标与铺砌定理、加强的分片平移与体积定理分别导出，两份各通过 Lean 默认内核、Lean paranoid、lean4lean、Nanoda、con-leche、con-ron 的回放。局部分量无穷性及行列式为 6 的例子另行导出并通过 Nanoda。Mac 无 Linux 的 bubblewrap 工具，回放没有沙箱隔离，记录中保留了相关警告。上述检查针对形式声明及证明项，数学解释仍可独立审读。源码包内附回放日志和证明导出哈希，未包含大体积的导出文件。
