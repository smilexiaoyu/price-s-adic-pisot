# 共同矩阵 S-adic Pisot 定理：形式化证明说明

日期：2026-12-11。

本项目在所提供的 PRICE 证明源码上，补全从复现指令序列到任意指令序列的桥接。最终目标与证明分别位于 `CommonMatrix/Target.lean` 和 `CommonMatrix/Complete.lean`。源码包同时保留实际调用的 PRICE 证明依赖。

## 1. 准确命题

设字母表 \(A\) 有 \(d\ge2\) 个字母，\(I\) 是非空有限指标集。对每个 \(a\in I\)，给定代换

\[
\sigma_a:A\longrightarrow A^*.
\]

所有代换具有同一个列计数关联矩阵

\[
M_{ij}=|\sigma_a(j)|_i\in\mathbb Z_{\ge0}.
\]

假设：

1. **本原性**：存在 \(b\ge1\)，使 \(M^b\) 的每个矩阵元均严格为正。
2. **幺模性**：\(\det M=\pm1\)。Lean 中写作 `IsUnit M.det`。
3. **不可约 Pisot 条件**：\(M\) 的特征多项式在 \(\mathbb Q[X]\) 中不可约；存在实根 \(\beta>1\)，其余全部复根 \(z\) 满足 \(|z|<1\)。

对每一个无限指令序列 \(\omega\in I^{\mathbb N}\)，令

\[
\boldsymbol\sigma_\omega=(\sigma_{\omega_0},\sigma_{\omega_1},\ldots).
\]

其语言准确地定义为

\[
\mathcal L_\omega=\{u:\exists n\ge0,\ j\in A,\quad
u\text{ 是 }\sigma_{\omega_0}\cdots\sigma_{\omega_{n-1}}(j)\text{ 的有限因子}\}.
\]

这里取的是指定指令序列的初始复合。`Price.Directive.space` 是由该语言定义的实际双向符号空间，`oneSpace` 是实际单向符号空间；两者的动力学都是通常的左移。

**最终定理：上述单向、双向符号移位分别具有唯一不变概率测度和纯离散谱，并且分别与同一个 \((d-1)\) 维环面平移可测同构。结论对每一个 \(\omega\) 成立。**

频率向量在选定 \(\omega\) 之前构造，满足

\[
f_i>0,\qquad\sum_i f_i=1,\qquad Mf=\beta f.
\]

省去任意一个坐标 \(p\in A\) 后，源码中的环面平移向量是

\[
\alpha=(-f_i\bmod1)_{i\ne p}.
\]

负号来自投影约定“字母计数减去词长乘以频率”。两种符号系统使用同一个 Haar 概率测度环面。可测同构在不变的满测度 Borel 子集上给出。

最终假设没有附加指令复现性、均衡性、强重合、瓦片铺砌、边界零测度或谱结论。代换不擦除由幺模性推出；非空性、极小性和所需的均衡性在证明中构造。

## 2. Lean 中的两个公开入口

```lean
CommonMatrix.pureDiscreteConjecture
CommonMatrix.PisotFamily.torus_realizations
```

第一个定理的返回类型是预先独立定义的 `CommonMatrix.PureDiscreteConjecture A I`。展开后是：

```lean
∀ F : CommonMatrix.Family A I,
  CommonMatrix.PisotFamily F → ∀ w : ℕ → I,
    Price.PureSystem (Price.Directive.shift (F.directive w) 0) ∧
    Price.PureSystem (Price.Directive.oneShift (F.directive w))
```

这里 `PureSystem T` 的含义是：存在唯一的 \(T\)-不变概率测度 \(\mu\)，并且 Koopman 算子在 **整个** \(L^2(X,\mu;\mathbb C)\) 中的特征向量线性张成稠密。它没有改用人为指定的较小函数空间。

第二个定理还给出实际构造的 `MeasuredRealization`。该结构包含源系统概率测度、不变性、唯一性、相位映射保测度、源与目标的满测度集合、这些集合上的 Borel 等价及动力学共轭关系。单纯声称“存在一个纯点谱因子”不满足这个结构。

## 3. 从原始矩阵条件构造复现情形所需数据

### 3.1 正整数次幂仍然不可约

对于 Pisot 根 \(\beta\)，证明

\[
\mathbb Q(\beta^m)=\mathbb Q(\beta)\qquad(m\ge1).
\]

令 \(K=\mathbb Q(\beta^m)\)。\(\beta\) 在 \(K\) 上的最小多项式整除 \(X^m-\beta^m\)。它的任意复根既是 \(\beta\) 的有理共轭，又与 \(\beta\) 有相同的 \(m\) 次幂，因此模长大于一。Pisot 条件迫使该根等于 \(\beta\)。特征零下可分性说明相对次数为一。由次数比较，\(M^m\) 的特征多项式不可约。

对应：`adjoin_pisot_pow`、`IrreduciblePisot.pow_irreducible`。

### 3.2 可求和的横向误差

由特征多项式不可约和特征零下可分性，构造复特征向量基。任何消去扩张方向的线性泛函，只能看到模长小于一的特征值，因此沿矩阵幂的列向量取值绝对可求和。

把扩张方向归一化，得到实向量 \(f\)，并证明

\[
E_n(i,j)=(M^n)_{ij}-f_i\sum_k(M^n)_{kj},
\qquad
\sum_{n=0}^{\infty}|E_n(i,j)|<\infty.
\]

归一化分母非零通过非空代换字的整数长度不能趋于零来证明。\(f\) 的严格正性及其环面平移的稠密性，由一个常值指令对应的原 PRICE 频率定理和频率唯一性识别得到。

对应：`IrreduciblePisot.summable_transverse`、`PisotFamily.summable_columns`、`PisotFamily.frequencyData`。

### 3.3 同时控制全部指令、全部尾部

切割一个合法因子，每一层最多留下左右两个不完整的代换字。有限代换族给出一层词长的共同上界，上一步的可求和误差因而给出一个统一常数 \(D\)：

\[
\bigl||u|_i-|u|f_i\bigr|\le D
\]

对所有指令、所有起始层、所有合法词 \(u\) 和全部字母 \(i\) 都成立。等长词计数之差随之有统一上界。

对于前缀复现的指令，复现时刻与共同正矩阵幂再构成真正的 `PRIC` 见证。因此原 PRICE 源码的次数为一结论可以直接使用。

对应：`Family.uniform_discrepancy_of_summable`、`PisotFamily.uniform_balance`、`PisotFamily.recurrent_pric`。

## 4. 新桥接：把复现情形扩展到全部指令

### 4.1 构造实际的紧致集合图

对每个实际 `PRIC` 见证的每一层，取其字母瓦片 \(K_i\)，并沿共同频率方向加厚：

\[
B_i=\{x+t f:x\in K_i,\ 0\le t\le1\}.
\]

这是 \(d\) 维棱柱，因而可以直接使用 \(\mathbb R^d\) 的 Lebesgue 体积。把“对应尾指令、棱柱中的点”全部收集起来，在 \(I^{\mathbb N}\times\mathbb R^d\) 中取闭包。令 \(\widehat B_i(\omega)\) 为该闭包在指令 \(\omega\) 上的纤维。

统一误差界把所有棱柱放入一个共同有界盒子；指令空间紧致。因此整个集合图紧致。这个构造不要求连续地选择符号起点。

对应：`FrequencyData.observed`、`fiber`、`compact_graph`。

### 4.2 体积上半连续与真实矩阵不等式

紧致集合图的纤维体积上半连续。证明使用外正则性：包含极限纤维的开集，最终包含附近全部纤维。令

\[
m_i(\omega)=\operatorname{vol}(\widehat B_i(\omega)).
\]

原 PRICE 棱柱集合方程经闭包传递，给出新纤维的一步包含关系。按代换字中每个字母出现的位置计数，并使用仿射映射的体积因子 \(1/\beta\)，得到

\[
m_i(\omega)\le\frac1\beta\sum_j M_{ij}m_j(T\omega),
\]

其中 \(T\) 是指令左移。这个不等式已经从实际集合和实际矩阵推导，未作为最终目标的额外假设。

对应：`upperSemicontinuous_measureReal_of_compact_graph`、`FrequencyData.fiber_step`、`FrequencyData.mass_step`。

### 4.3 加权最大值与复现点原理

定义

\[
r(\omega)=\max_i\frac{m_i(\omega)}{f_i},
\qquad
P_{ij}=\frac{M_{ij}f_j}{\beta f_i}.
\]

矩阵 \(P\) 非负且每行之和为一。因此

\[
r(\omega)\le r(T\omega).
\]

\(r\) 上半连续，所以每个超水平集 \(\{r\ge c\}\) 闭且正向不变。任意非空紧致正向不变集含有复现点：取极小的非空闭正向不变子集，然后考察其中一个点的轨道尾部闭包。

因此，如果所有复现点满足 \(r\le1\)，则全部指令都满足 \(r\le1\)。否则一个非空的 \(r>1\) 闭超水平集会含有违反该界的复现点。

对应：`exists_recurrentPoint_of_isCompact`、`upperSemicontinuous_le_of_recurrent`、`mass_le_of_recurrent`。

这里用的是上半连续性与沿移位不减性的结合。仅凭“复现点稠密”，不足以推出同一个上界。

### 4.4 两个必须完成的几何包含关系

为使抽象质量转移确实作用于符号系统，证明两个具体结论。

第一，在一个真实 `PRIC` 指令处，闭图纤维等于它原来的 PRICE 棱柱。若两条指令有相同的前 \(m\) 个代换，其深度 \(m\) 的超词相同；相应棱柱点的距离最多为共同收缩余项的两倍，且该余项趋于零。这排除了闭图在复现指令处增加额外点。原 PRICE 次数为一定理于是给出

\[
m_i(\omega)=f_i
\]

在复现指令处成立。

第二，对任意指令的实际对齐前缀瓦片，其棱柱包含在闭图纤维中。证明周期性重复越来越长的初始代换块，使用对应周期指令的 PRICE 瓦片逼近每个实际前缀标记；误差仍由趋于零的共同余项控制。再对标记取闭包。

对应：`FrequencyData.fiber_eq_price`、`FrequencyData.aligned_prism_subset`。结合质量转移即得：

\[
\operatorname{vol}(B_i(\omega))\le f_i
\qquad\text{对每个指令及每个字母成立。}
\]

这是 `FrequencyData.prism_bounds`。

## 5. 从体积上界回到真实谱结论

共同矩阵的本原性保证实际符号系统非空且极小。统一误差界给出紧致前缀轨迹，由此前缀提升产生连续的环面相位映射。频率的有理独立性给出稠密环面平移，相位映射满射。

字母编码单元覆盖整个环面；单元的 Haar 测度不超过对应棱柱的体积。因此

\[
1\le\sum_i\operatorname{Haar}(C_i)
\le\sum_i\operatorname{vol}(B_i)
\le\sum_i f_i=1.
\]

覆盖中的不等式必须取等；不同字母单元的交集为零测集。去掉这些交集在所有整数平移下的轨道，编码成为满测度集合上的一一对应。

随后使用源码中已证明的 `PhaseCoding.torus_realization`，得到真实单向和双向移位与 Haar 环面平移的可测同构、唯一不变概率，以及完整 \(L^2\) 空间上的纯离散谱。单向结论通过双向未来坐标映射的满射性及相位在相同未来上的一致性构造。

对应：`PisotFamily.minimal`、`PisotFamily.future_surjective`、`FrequencyData.cell_below_prism`、`FrequencyData.mass_iff`、`PisotFamily.torus_realizations`。

## 6. 验证方式与结果的使用范围

本次交付的验证记录位于 `verification/`。应同时核对：最终声明的类型、交付源码的 SHA-256、空目录重编译记录、公理审计、从该重编译结果导出的证明文件，以及外部检查器结果。

`lake check --from-export` 对导出文件的接受，必须与同一份源码重建及哈希记录联系起来。检查器接受另一个导出文件，不能替代当前源码的验证。Mac 上若使用了禁用沙箱选项，记录会明确说明；这与数学内核是否接受证明项是不同的验证维度。

源码目标只涵盖这里明确给出的共同矩阵情形。一般变矩阵的 S-adic 情形、不具幺模性的情形、可约 Pisot 型情形不在本次定理之内。本项目独立交付，没有在本次任务中提交或合并 PaperLib PR。形式化验证的结果也不等于已完成外部同行评审。

历史问题的定位可参见 Arnoux、Mizutani、Sellami 的 *Random product of substitutions with the same incidence matrix*，§6.1：<https://arxiv.org/abs/1301.7316>。本说明以上的证明链对应本次交付源码；所复用的原 PRICE 基础及精确来源见 `PROVENANCE.md`。
