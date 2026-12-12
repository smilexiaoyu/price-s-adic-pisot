# 移动频率、绝对横向收缩与整数返回

本文逐项对应 `Moving/Frequencies.lean`、`Moving/Transport.lean`、`Moving/Normalize.lean` 和 `Moving/Returns.lean` 的现有声明。记字母为 \(0,1\)，第 \(s\) 层的列计数矩阵为 \(D_s\)，实际有序积为
\[
P_{s,n}=D_sD_{s+1}\cdots D_{s+n-1},\qquad P_{s,0}=I.
\]
所有矩阵乘法均按这个顺序进行。记 \(\mathbf1^Tx=x_0+x_1\)，归一化单纯形为 \(\Delta=\{f\in\mathbb R^2\mid f_i\ge0,\ \mathbf1^Tf=1\}\)，并定义
\[
\pi_f x=x-(\mathbf1^Tx)f.
\]
Lean 中的 `Drift.normed` 表示 \(f\in\Delta\)，`Drift.between D f g` 表示存在 \(r>0\) 使 \(Dg=rf\)。`Drift.tight D q` 表示每列均满足 \(|\det D|\le q\sum_iD_{ij}\)。

## 1. 兼容归一化尾部向量存在

若每个 \(D_s\) 的整数条目严格正，则存在 \((f_s)_{s\ge0}\in\Delta^{\mathbb N}\) 和正数 \(r_s\)，满足
\[
D_sf_{s+1}=r_sf_s\qquad(s\ge0).
\]
这就是 `Drift.frequencies` 的结论。该声明只用逐层严格正性。

为证明它，先考虑单步。若 \(g\in\Delta\)，由于 \(D_{ij}\ge1\)，每个坐标均满足 \((Dg)_i\ge\sum_jg_j=1\)。所以 \(r=\mathbf1^TDg>0\)，取 \(f=Dg/r\) 即可。这对应文件内的 `pushed_pos` 与 `step_exists`。

固定终点层 \(n\) 和终点向量 \((1/2,1/2)\)，逐层向下归一化，得到满足前 \(n\) 条兼容等式的序列。这是文件内的 `chain`。定义
\[
C_n=\{(f_s)\in\Delta^{\mathbb N}\mid D_sf_{s+1}=(\mathbf1^TD_sf_{s+1})f_s\text{ 对所有 }s<n\}.
\]
各 \(C_n\) 非空且递减。定义中的各坐标非负条件、坐标和条件和兼容等式均闭，故 \(C_n\) 是乘积空间中的闭集。\(C_0\) 是紧集 \([0,1]^{\mathbb N\times\{0,1\}}\) 的闭子集。因此 \(\bigcap_nC_n\ne\varnothing\)。取交中的序列，再由严格正性得到每个伸长因子为正。

这个声明构造的是兼容的归一化尾部向量。合法词的频率解释和唯一不变测度由后续偏差及谱论模块给出。

## 2. 沿实际块归一化

只要每层都有 \(D_sf_{s+1}=r_sf_s\) 且 \(r_s>0\)，归纳得到
\[
P_{s,n}f_{s+n}=r_{s,n}f_s,\qquad
r_{s,n}=\prod_{t=0}^{n-1}r_{s+t}>0.
\]
`Drift.between_block` 形式化了存在正 \(r_{s,n}\) 的结论，空块取 \(r_{s,0}=1\)。归纳步骤使用 `Price.Directive.mat_append`，将新加入的一层乘在原块的右侧。

若又有 \(\mathbf1^Tf_s=1\)，对上式求坐标和，得 \(r_{s,n}=\mathbf1^TP_{s,n}f_{s+n}\)。因此
\[
f_s=\frac{P_{s,n}f_{s+n}}{\mathbf1^TP_{s,n}f_{s+n}}.
\]
`Drift.between.normalization` 证明了这个分母为正及归一化等式。该声明的形式只要求目标向量归一化，并允许源向量任意。

## 3. 二维行列式恒等式给出绝对收缩

对 \(f\in\Delta\)，写
\[
W(x,f)=x_0f_1-x_1f_0.
\]
由 \(f_0+f_1=1\)，有 \((\pi_fx)_0=W(x,f)\) 和 \((\pi_fx)_1=-W(x,f)\)，故两个坐标的绝对值均等于 \(|W(x,f)|\)。文件内的 `wedge` 对整数向量证明这个恒等式。

设 \(f,g\in\Delta\)，\(Dg=rf\) 且 \(r>0\)。行列式的双线性给出
\[
rW(Dz,f)=W(Dz,Dg)=\det(D)W(z,g).
\]
所以对每个整数向量 \(z\) 和每个坐标 \(i\)，有精确比例
\[
\left|(\pi_fDz)_i\right|
=\frac{|\det D|}{r}\left|(\pi_gz)_i\right|.
\]
又有 \(r=\sum_jc_jg_j\)，其中 \(c_j=\sum_iD_{ij}\) 为列和。若每列满足 \(|\det D|\le qc_j\)，乘以非负数 \(g_j\) 后求和，得到 \(|\det D|\le qr\)。因此
\[
\left|(\pi_fDz)_i\right|\le q\left|(\pi_gz)_i\right|.
\]
`Drift.decay_one` 直接形式化上述界及其行列式计算。其声明接受 `tight D q`、两个 `normed` 证明及 `between D f g`。它允许行列式为负。

若全部层共用 \(q\ge0\) 的列和界，对有序块归纳便得到
\[
\left|(\pi_{f_s}P_{s,n}z)_i\right|
\le q^n\left|(\pi_{f_{s+n}}z)_i\right|.
\]
这正是 `Drift.decay`。当 \(q<1\) 时，它给出沿移动频率的绝对指数衰减。原题的有限矩阵族可取 \(q=\max_D |\det D|/m(D)<1\)。收缩前后的向量都保留原整数计数尺度，没有除以块的 Perron 伸长率。

## 4. Bohr 返回给出精确整数词长

固定实际切口 \(m\)，令 \(P=P_{0,m}\)。由第 2 节，存在 \(r>0\) 使 \(Pf_m=rf_0\)。置 \(a=r^{-1}f_m\)，则 \(Pa=f_0\)。考虑原点附近误差向量 \(e\in\mathbb R^2\) 的条件
\[
|\mathbf1^TPe|<1,\qquad |(\pi_{f_m}e)_i|<1\quad(i=0,1).
\]
各表达式连续且在零点消失，所以这些严格不等式定义零的邻域。

将 \(a_0,a_1\) 投影到单位圆，Prism 的 `Nonunit.near_round` 给出零的一个 Bohr 邻域，使其中每个非负整数返回时间 \(k\) 都存在整数向量 \(v\)，满足 \(e=v-ka\) 落在上述邻域。具体可将每个 \(ka_i\) 取最近整数，有限个模一误差同时足够小即可。

由于 \(Pa=f_0\) 且 \(\mathbf1^Tf_0=1\)，第一条误差条件成为
\[
\left|\mathbf1^TPv-k\right|<1.
\]
\(P\) 和 \(v\) 的条目均为整数，因此括号中的量是整数，只能等于零。又因 \(\pi_{f_m}a=0\)，第二组误差条件给出 \(|(\pi_{f_m}v)_i|<1\)，从而有
\[
\mathbf1^TPv=k,\qquad |(\pi_{f_m}v)_i|\le1\quad(i=0,1).
\]
`Drift.Return σ f m k` 正是最后这组性质，`Drift.near` 证明其在零的某个 Bohr 邻域内对所有非负整数 \(k\) 成立。邻域可依赖 \(σ,f,m\)。该步骤不要求矩阵逆把整数向量映到整数向量。

这里得到的是展开后计数差的精确整数和。后续真实切口与计数向量恒等式把它转成两处词出现位置相差恰好 \(k\)。本模块不假设已存在匹配词，也未单独主张谱结论。

## 源码对应和审核范围

| 文件 | 公开声明 | 精确职责 |
|---|---|---|
| `Frequencies.lean` | `Drift.frequencies` | 逐层严格正性推出兼容的归一化尾部向量 |
| `Normalize.lean` | `Drift.between_block` | 按真实矩阵顺序复合相邻层的正伸长关系 |
| `Normalize.lean` | `Drift.between.normalization` | 正的坐标和与归一化商公式 |
| `Transport.lean` | `Drift.decay_one` | 一层的行列式绝对收缩界 |
| `Transport.lean` | `Drift.decay` | 任意起点和任意实际层数的 \(q^n\) 界 |
| `Returns.lean` | `Drift.Return`、`Drift.near` | Bohr 邻域中精确的整数计数和与尾部投影界 |

本说明逐项依据上述源码。完整重建、公理审计及额外检查器记录见根目录 README.md 与 evidence。
