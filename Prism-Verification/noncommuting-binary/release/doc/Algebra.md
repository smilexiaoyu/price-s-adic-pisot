# 二阶有序乘积的不可约 Pisot 性质

本文对应 `Moving/Pisot.lean`。所有矩阵均为 $2\times2$ 整数矩阵。定义
\[
m(M)=\min\{M_{00}+M_{10},M_{01}+M_{11}\},\qquad
r(M)=\frac{|\det M|}{m(M)}.
\]
Lean 中分别为 `Drift.minCol` 和 `Drift.ratio`。`Drift.Good M` 要求每个矩阵元严格正、行列式非零，以及行列式绝对值严格小于每个列和。它等价于逐项正和 $0<|\det M|<m(M)$。行列式可以为 $1$ 或 $-1$，因此这一模块包含幺模情形。

## 最小列和与乘积

对任意列 $j$，正性给出
\[
\sum_i(MN)_{ij}
 =\sum_k\Bigl(\sum_iM_{ik}\Bigr)N_{kj}
 \geq m(M)\sum_kN_{kj}
 \geq m(M)m(N).
\]
这就是 `Good.min_mul_col`，取两列的最小值得 `Good.min_mul`。因 $MN$ 逐项正、行列式非零，并且
\[
|\det(MN)|=|\det M|\,|\det N|
 <m(M)m(N)\leq m(MN),
\]
得到 `Good.mul`。上述步骤始终按 $MN$ 的实际顺序进行，不使用交换性。`Good.primitive` 直接以一次幂为严格正幂。

## 两根的界

写 $M=\begin{pmatrix}a&b\\c&d\end{pmatrix}$，设
\[
s=\sqrt{(a-d)^2+4bc},\qquad
x=\frac{a+d+s}{2},\qquad
y=\frac{a+d-s}{2}.
\]
由 $b,c>0$ 得 $x>a$。二次公式还给出
\[
x+y=\operatorname{tr}M,\qquad xy=\det M,\qquad
(a+c-x)b+(b+d-x)(x-a)=0.
\]
若 $x<m(M)$，后一等式左边两项都严格正，矛盾。因此 $x\geq m(M)$。行列式是非零整数，故 $m(M)>|\det M|\geq1$，从而 $x>1$。于是
\[
0<|y|=\frac{|\det M|}{x}<1.
\]
这给出 `Good.roots` 中的全部结论。两根具有不同的模，故 $x$ 是唯一的扩张根，也是此正矩阵的 Perron 根。

## 不可约性

特征多项式为首一整系数二次式
\[
X^2-(\operatorname{tr}M)X+\det M.
\]
若它在有理数域有根，该根是有理代数整数，因而是整数。另一根是整数迹减去此整数，仍为整数。特别地 $y$ 是整数，这与 $0<|y|<1$ 矛盾。Lean 的 `integral_root` 用整数环的整闭性证明有理根为整数，`Good.pisot` 再用二次多项式的无有理根判据证明不可约，并以两个根的分解核对全部复根。这一证明未假定原矩阵预先不可约或满足 Pisot 条件。

## 任意非空混合块

设 $P=D_1\cdots D_n$，$n\geq1$，每个 $D_i$ 满足 Good。递推应用乘积结论得到
\[
m(P)\geq\prod_{i=1}^n m(D_i),\qquad
P\text{ 满足 Good}.
\]
因此 $P$ 本原且不可约 Pisot。若其两根为 $\lambda>1$ 与 $\eta$，则
\[
\lambda\geq\prod_{i=1}^n m(D_i),\qquad
|\eta|
 =\frac{\prod_i|\det D_i|}{\lambda}
 \leq\prod_{i=1}^n r(D_i)<1.
\]
这对应 `Drift.product_roots`。代码同时核对
\[
\Bigl(\prod_i r(D_i)\Bigr)\Bigl(\prod_i m(D_i)\Bigr)=|\det P|.
\]
`Good.ratio_pos`、`Good.ratio_lt_one` 给出 $0<r(M)<1$。`Good.tight_ratio` 则给出每列的估计
\[
|\det M|\leq r(M)\sum_iM_{ij},
\]
供移动频率的绝对收缩公式使用。本模块的谱界本身尚未证明移动投影误差界，该步骤由后续的行列式与移动频率恒等式承担。

## 逐步 Pisot 的反面检查

取用户指定的 $C,D$。二者分别具有特征根 $(5\pm\sqrt{13})/2$ 和 $3\pm\sqrt5$，各自为不可约 Pisot 矩阵。然而 $CD$ 的特征多项式为 $X^2-11X+12$，较小根 $(11-\sqrt{73})/2>1$。这一检查对应 `Moving/Examples.lean` 的 `Drift.Negative.pisot_C`、`pisot_D`、`expanding` 和 `not_pisot_product`。

两矩阵均不满足本模块的列和限制，因为 $m(C)=m(D)=2$，而行列式绝对值分别为 $3,4$。该例证明单步 Pisot 条件不能自动保证混合积收缩。它没有给出本题原始假设下的反例，也没有证明任何代换系统的谱非离散。
