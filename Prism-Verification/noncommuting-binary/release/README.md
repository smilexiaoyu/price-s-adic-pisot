# 二字母非交换、统一收缩 S-adic Pisot 系统

[逐项证明](Proof-ZH.md) · [主定理](Moving/Main.lean) · [重合的核心证明](Moving/Uniform.lean) · [精确回归](regression/README.zh.md)

## 已证明的范围

设有限族中每个二阶整数矩阵都逐项严格正，且
\[
0<|\det D|<m(D),\qquad m(D)=\min_j\sum_iD_{ij}.
\]
每一层的关联矩阵任取该族中的一个，每个像词内部的字母次序均任意。Prism 原双向合法移位存在唯一不变概率测度，并在该测度下具有纯离散谱。

原题的非幺模双矩阵情形由 `Drift.pair` 直接覆盖。证明自然给出更强的 `Drift.finite_family`，允许有限个生成矩阵以及行列式为 ±1 的生成元。仍要求严格正性和非零行列式。没有推广到零条目的矩阵、奇异矩阵、无限矩阵族或更大的字母表。

| 验收入口 | 精确职责 |
|---|---|
| `Drift.pair` | 两个正矩阵、两个非幺模条件、两列和界及逐层的二选一关联矩阵，直接推出原系统的 `Price.PureSystem` |
| `Drift.finite_family` | 任意有限指标类型，逐生成元的原始矩阵条件，逐层关联矩阵归属，得到同一谱论终点 |
| `Drift.product_roots` | 每个非空实际有序积本原且不可约 Pisot，Perron 根及另一根的乘积界 |
| `Drift.decay` | 沿移动频率的绝对横向收缩，统一因子为 \(q^n\) |
| `Drift.uniform` | 先选统一深度界，再量化全部指令及尾部，得到同时覆盖真实整数重叠的切口 |
| `Drift.near`、`Drift.length_match` | Bohr 返回给出精确的整数和，实际匹配副本的距离恰等于整数 \(k\) |
| `Drift.Example.all_orders` | 首例两个矩阵所允许的全部 58 条代换规则及其任意切换 |
| `Drift.Negative.not_pisot_product` | 用户指定 \(C,D\) 的混合积非 Pisot，不涉及系统的谱反例 |

`Price.PureSystem` 中不变概率的唯一性遍及全部不变概率。`Price.DiscreteSpectrum` 要求复数 \(L^2\) 中 Koopman 特征向量线性包稠密。相关定义在 `Moving/Audit.lean` 中原样输出。最终声明没有重合、池覆盖、PRICE、预先存在频率或谱结论等前提。内部的 `Good`、`Bounds`、`Track` 均由原始数据构造。

## 关键接口改写

旧 `Twin.shared_push` 和 `Twin.Frame.lens` 依赖公共正左 Perron 向量。首例的交换子行列式为 1，排除了共同非零左右特征向量。这里以真实的整数词长定义 `Cross`，再通过 `Drift.transfer` 传到临时周期块自己的正 Perron 长度。

严格小于 1 的横向误差与整数性保证一个有正坐标的向量全部坐标非负。重复表论证取较晚切口，同时控制位移及两个端点。临时周期命中的递归后代依靠 `hit_signs` 留在统一整数池中。所有词代换均保持原顺序。

`Drift.near` 使用 \(|\mathbf1^TPv-k|<1\) 和整数性得到 \(\mathbf1^TPv=k\)。`placement` 直接在实际整数位置选父字母，整个谱论主链无需共同的物理长度。

## 最小复验

在解压根目录使用 Python 3.10 或更新版本，保留默认断言。

```sh
python3 check.py
JOBS=3 lake env python3 verify.py ../moving-fresh
```

第一行核对随包收据、源码散列并重新计算全部精确回归，不运行 Lean。第二行从尚不存在的目录建立全新的项目输出并重新审计。所有本地 280 个 Lean 源文件均重新编译。

如果已有锁定依赖缓存，可直接传其 `packages` 目录，无需更新依赖。

```sh
JOBS=3 python3 verify.py ../moving-fresh /absolute/path/to/.lake/packages
```

也可预先将 `LEAN_PATH` 设为九个锁定依赖的 `.lake/build/lib/lean` 路径，用冒号连接，再运行 `python3 verify.py ../moving-fresh`。脚本先核对九个 Git HEAD，再严格隔离项目输出和外部缓存。目录路径须含 `/packages/` 以便识别外部缓存。若从全新安装开始，按 `lean-toolchain` 配置 Lean 4.36.0，使用锁文件获取相应版本的依赖缓存。

本次实际分两阶段运行以下命令，前缀环境为已核对的锁定依赖路径。第二阶段核对第一阶段的路径、版本、源码散列和产物后，在同一空白起始输出中添加 Moving 模块。

```sh
python3 cache.py > ../logs/cache.log
JOBS=3 python3 fresh.py ../clean Commute.Audit Powers.Audit > ../logs/twin.log 2>&1
python3 finish.py ../clean ../logs/twin.log > ../logs/audit.log 2>&1
```

每次 Lean 编译使用 `-j2 -DwarningAsError=true`。随包 `evidence/base.log` 仅将首行本机完整搜索路径替换为说明，保留其余原始输出。分阶段复验时须传入本次新生成的日志。

## 复用与隔离

PR #5 固定基线为 [4a46aca2a1b20aa8d3964855c41b9f64bb81592a](https://github.com/smilexiaoyu/price-s-adic-pisot/tree/4a46aca2a1b20aa8d3964855c41b9f64bb81592a/Prism-Verification/bounded-powers)。其组装后 240 个 Lean 文件及此前交换矩阵族的 21 个 Lean 文件均原样保留。`evidence/PR5.sha256` 和 `evidence/Twin.sha256` 为这两版既有交付的散列清单。整包清单为根目录 `SHA256SUMS`。

本次在独立 macOS 工作目录完成重建，开发输出与干净输出分离。本发布叠在交换矩阵族 PR #6 上，不修改任何既有证明。

| 模块 | 复用或新增的职责 |
|---|---|
| 原 Price、CommonMatrix、PaperLib、Nonunit、Powers、Commute | 原语言与双向系统定义、平稳真实重合、Bohr 邻域、Gaps → Mean → PureSystem。原源码全部保持不变 |
| Moving/Basic、Base | 二阶矩阵、兼容向量、原始界及真实有序块 |
| Moving/Pisot | 有序混合积的谱及不可约性 |
| Moving/Frequencies、Normalize、Transport | 紧性构造兼容尾部向量、归一化、行列式绝对收缩 |
| Moving/Language、Balance | 非空、极小性、统一合法词偏差 |
| Moving/Signs、Pool | 整数符号引理、真实长度重叠、统一有限池、覆盖与后代入池 |
| Moving/Periodic、Uniform | 复用平稳重合、较晚切口重复表、命中回推 |
| Moving/Returns、Scale、Placement、Gaps | 精确整数返回、首过尺度、实际切口拼接和既有谱论终点 |
| Moving/Main、Examples、Audit | 原始数据接口、正反例和全部审计入口 |

新增目录包括 18 个证明模块及一个审计模块。该数量仅说明检查范围。主定理成立的依据是原始声明的完整证明及其依赖检查。

## 验证层次

源码重建、公理审计、默认内核回放和独立检查器的记录放在 `evidence` 中。它们分别说明不同范围的检查。外部依赖按锁定缓存使用，本次未从源码重建 Lean 工具链或 mathlib，也未运行 Linux 重建。

有限回归与 Lean 主证明互相独立。回归采用整数及有理数，指定规则对的整池最小深度为 6，全部 58 条规则为 8。下界由实际展开词核验。这两个深度仅针对回归定义的池，不宣称是一般定理的最优界，也不宣称每个下界状态实际出现在 Gaps 放置中。

## 额外检查器的复验

工具链 bin 目录装有 `leanexport`、`leanchecker` 和 `nanoda_bin` 时，先完成上述干净重建，再运行

```sh
lake env bash replay.sh ../moving-fresh/olean modules
lake env bash replay.sh ../moving-fresh/olean external ../moving-export
```

导出目录须尚不存在。第一行逐模块分进程回放新声明。第二行导出 `Drift.pair`、`Drift.finite_family`、`Drift.Example.all_orders`、`Drift.uniform` 及其传递依赖，并依次由默认内核和 Nanoda 检查同一份 NDJSON。`nanoda.json` 只允许 `propext`、`Classical.choice`、`Quot.sound`，对任何其他公理报错。四个根以外的其他声明没有另作独立根导出。

原始大导出留在独立工作目录下的 `external/pair.ndjson`，包中提供源码、导出命令、散列、根核对和检查器记录。不同环境重导的字节顺序可变化，应核对定理类型和检查器接受结果。


## 本次实际结果

| 检查 | 运行结果 |
|---|---|
| 锁定依赖 | 9 个包的 Git HEAD 与锁文件完全一致。Cli 只有源码检出，未构建库目录，此导入链无需其二进制 |
| 干净源码重建 | macOS arm64，Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。原 261 个及新增 19 个本地源文件全部重新编译，退出码均为 0 |
| 公理审计 | 35 个入口通过。仅 `propext`、`Classical.choice`、`Quot.sound`，含双矩阵、有限族、正例及统一重合 |
| 新模块回放 | `leanchecker --verbose Moving.<模块>` 分进程回放全部 19 个模块，零失败 |
| 同一导出的默认内核检查 | `leanchecker --from-export pair.ndjson` 接受，外部检查脚本正常退出 |
| 独立检查器 | Nanoda 接受四个根及其传递依赖，共 63,054 条声明，零错误。四个主声明和标准公理均回印在 `evidence/external.log` |
| 独立数据核对 | `export_roots.py` 逐行核对导出中的根均为定理，公理集合恰为三项标准公理，导出元数据为 Lean 4.36.0 |
| 精确回归 | 全部 58 条规则、45 个长度比类，纯整数及有理数复算。指定规则最小整池深度 6，全部规则最小整池深度 8，两条下界均有真实词见证 |

`evidence/base.log`、`audit.log` 分别记录两阶段重建。`single.log` 记录模块回放，`external.log` 同时记录导出大小、散列、默认内核接受与 Nanoda 完整输出。`roots.json` 核对导出对象，`tools.json` 记录实际执行的四个二进制散列。

原始导出共 8,448,218 行、454,985,540 字节，SHA-256 为
`0bf81d9a0db2e1fcbddb08213c156882c817131900a9547be65fd992c2a1b0ed`。
本发布不含大导出。下面的复验命令可重新生成同一范围的证明导出。

本次没有运行 lean4lean，也没有进行 Linux 重建。Nanoda 回印时按配置省略证明体，显示的下划线是输出格式，原始导出包含实际证明项。检查器结果依据完整导出的实际接受记录。
