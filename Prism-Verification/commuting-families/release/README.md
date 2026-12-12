# 交换矩阵族 S-adic Pisot 系统的唯一遍历性与纯离散谱

[主定理源码](Commute/Main.lean) · [逐项证明](Proof-ZH.md) · [Lean 原始声明及公理输出](evidence/audit.log) · [正反例与回归方法](regression/README.zh.md)

## 定理范围

在任意有限离散字母表上，原假设下的两个交换矩阵可逐层任意切换，每列可独立任意排列。结论对有限个两两交换的矩阵也成立。每个生成矩阵仍须非负整数、本原且满足不可约 Pisot 条件。行列式可以是单位。原样使用 Prism 的双向合法移位。无额外的指令周期性、复现、PRICE、预设重合、共同底矩阵或词交换假设。这里不讨论几何共轭和平铺，也不声称解决无界矩阵集的情形。

| 验收入口 | 作用 |
|---|---|
| `Twin.commuting_pair` | 任意有限离散类型 A 上的双矩阵终点，直接推出 `Price.PureSystem (Price.Directive.shift σ 0)` |
| `Twin.pair` | 同一结论在 `Fin n` 上的简洁声明 |
| `Twin.finite_family` | 用有限类型 J 编号，层层仅要求存在某个指标给出该关联矩阵 |
| `Twin.uniform_all` | 先取池与统一深度界，再量化所有指令和所有起点，存在一个同时命中整池正长状态的真实切口 |
| `Twin.Example.all_orders` | 对行列式 2 与 −7 的矩阵，全部像词排列的直接谱论结论 |
| `Twin.Example.diagonal`、`Twin.Example.square` | 退化到共同矩阵和 #5 的两幂情形 |
| `Twin.Negative.transverse`、`Twin.Negative.not_pisot` | 交换且同向仍可有横向增长。该例违反 Pisot 条件 |

任意类型声明中的 Fintype、DecidableEq、离散拓扑与 Borel 可测结构给出有限字母表及其通常结构。指令从零层开始。`Price.PureSystem` 中唯一性遍及全部不变概率。`Price.DiscreteSpectrum` 要求复数二次可积函数空间中 Koopman 特征向量线性包的闭包为全空间。`Commute/Audit.lean` 同时输出相关定义以供核查。

## 最小复验

在解压后的根目录使用 Python 3.10 以上版本，保留默认断言。下列命令分别检查已有收据、执行两组精确回归、重新构建。前两项不运行 Lean。

```sh
python3 check.py
python3 check.py --all
JOBS=3 lake env python3 verify.py ../twin-fresh
```

最后一个路径必须尚不存在。若是全新安装，先按 `lean-toolchain` 配置 Lean 4.36.0 并执行 `lake exe cache get`。若已有锁定的外部缓存，直接让 `LEAN_PATH` 指向九个依赖各自的 `.lake/build/lib/lean`，用冒号连接。可以先执行 `python3 cache.py` 核对 Git HEAD，再执行 `JOBS=3 python3 verify.py ../twin-fresh`。复验脚本只保留绝对路径中含 `/packages/` 的外部依赖目录。它在同一新建的 `olean` 目录中依次完成两阶段。完整重建和审计记录在所选目录的 `base.log` 和 `audit.log`。

本次实际从项目根目录使用外部缓存分别运行下列两阶段。第一阶段先创建全新的输出，第二阶段严格校验第一阶段的路径、源码散列、已有目标和版本后才新建 Commute 子目录。两个阶段均用 `lean -j2 -DwarningAsError=true`。若分步复验，须用第一阶段新生成的原始日志，不能用已隐去本机绝对路径的随包日志。

```sh
mkdir -p ../logs
JOBS=3 python3 fresh.py ../clean Powers.Audit > ../logs/prism.log 2>&1
python3 finish.py ../clean ../logs/prism.log > ../logs/audit.log 2>&1
```

## 复用与新增

基线为 [PR #5 指定提交](https://github.com/smilexiaoyu/price-s-adic-pisot/tree/4a46aca2a1b20aa8d3964855c41b9f64bb81592a/Prism-Verification/bounded-powers)，完整 SHA 为 `4a46aca2a1b20aa8d3964855c41b9f64bb81592a`。用该树的 `prepare.py` 组装依赖后，240 个原 Lean 源文件与 `release/SHA256SUMS` 完全一致。随包 [PR5.sha256](evidence/PR5.sha256) 为原清单，仅作基线来源记录，整包的哈希清单是根目录的 `SHA256SUMS`。项目沿用同一工具链与 Lake 依赖锁，另在本包的 Lake 配置中注册 Commute 目标。未修改上游仓库。

| 模块 | 证明职责 |
|---|---|
| 原 Price、CommonMatrix、PaperLib | 原系统和谱定义、单矩阵列误差、`exists_common_descendant_of_overlap` 等 |
| 原 Nonunit | 物理高度、正重叠、平稳切口、有限池、Bohr 邻域、Gaps、Mean、纯离散谱判据 |
| 原 Powers | 复用 `realize`、字母重标与矩阵重标。依 #5 的证明结构改写适用于混合块的部分 |
| Commute/Products、Language | 所有规则和实际词块、统一正性、增长、极小性、非空性 |
| Perron、Centralizer、Mixed、Rates、RatePisot、Block | 公共正左右特征向量、有理中心化子、乘积的域次数、伸长率及平稳接口。中心化子是另证的代数结论，主链用公共向量直接证明域次数 |
| Decay、Balance、Estimate、Frame | 横向误差的乘法与有限卷积、统一偏差、分块几何衰减、池的封闭性 |
| Uniform | 两表相同及实际切口归纳。周期化只用于排除持续不命中 |
| Scale、Returns、Placement、Gaps | 首过尺度、整数和、合法前缀入池、两个副本相距恰为 k、格块匹配 |
| Main、Example、Negative、Audit | 原始数据入口、正例、两项退化、收缩反面检查与公理审计 |

`Twin.Bank.pure` 在编号字母表上直接调用 `Nonunit.Gaps.mean` 和 `Nonunit.Mean.pure`。任意字母表证明把编号系统的匹配块逐坐标拉回原系统，调用同一条 `Chunks.sparse → Sparse.mean → Mean.pure` 链。最终声明无重合、偏差、池覆盖、谱性质等前置条件。

## 实际验收记录

| 项目 | 本次运行范围及结果 |
|---|---|
| 依赖 | `evidence/cache.log` 中九个依赖的 Git HEAD 与锁文件一致。Cli 只有检出的源码，无已构建库目录。本次导入无需其二进制。未从头重建 Lean 或 mathlib |
| 源码重建 | macOS arm64，Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。`evidence/base.log` 记录基线 240 个模块，`evidence/audit.log` 记录 Commute 21 个模块。261 个源文件散列逐一匹配 |
| 证明依赖 | `#print axioms` 的 37 个审计目标全部通过。双矩阵主定理与有限族定理都只依赖 `propext`、`Classical.choice`、`Quot.sound`。源文件扫描亦通过 |
| 默认内核 | `leanchecker --verbose Commute.<模块名>` 分进程回放全部 21 个新模块，零失败。见 `evidence/single.log`。该步骤从各模块的已有导入环境重放其新增声明 |
| 默认内核从空环境回放 | 同一份完整依赖导出经 `leanchecker --from-export` 接受，退出码 0。见 `evidence/from-export.log` |
| 独立检查器 | Nanoda 0.4.17 接受下列四个根及其传递依赖的同一份导出，共检查 63,146 条声明，零错误。`nanoda.json` 只允许三项标准公理，遇到其他公理即报错。`evidence/nanoda.log` 回印了所验声明，证明体因打印选项显示为下划线 |
| 数值回归 | Python 标准库整环精确复算，指定两条规则的 116 状态池最小统一深度 6。全部 3583 条规则的 228 状态池最小统一深度 9。两份输出均与记录逐字节相同。该计算不参与 Lean 证明 |

## 独立回放

从同一干净输出用 Lean 4.36.0 的 `leanexport` 3.1.0 导出 `Twin.commuting_pair`、`Twin.finite_family`、`Twin.pair`、`Twin.Example.all_orders` 及其传递依赖。用导出记录中的名称、声明类别和公理条目单独复核四个根，见 `evidence/roots.log`。这四个入口对应主结论和正例，其他审计入口未作为独立根导出。

原始 NDJSON 为 456,487,426 字节，SHA-256 为 `523e36573804461b0bf27f64cd3808c045e91e75f17b11ff0ff1e67db312115c`。见 `evidence/export-size.log`。文件留在本次独立工作目录下的 `external/pair.ndjson`，下载包用源码与重导命令代替大文件。导出字节顺序或私有名称可随环境变化，复验时请以四个声明类型和检查器接受为准。

工具链 bin 目录内有相应检查器时，在新的重建完成后可运行以下命令。导出目录须尚不存在。`replay.sh` 汇集本次分步执行的命令。

```sh
lake env bash replay.sh ../twin-fresh/olean modules
lake env bash replay.sh ../twin-fresh/olean external ../twin-export
```

首次尝试将 `Commute` 作为单个批量回放目标时，`leanchecker` 进程发生段错误，退出码 139。随后改为每个模块使用独立进程，所有模块均成功。另一次尝试中，安装的 `lean4lean` 无法读取 4.36.0 的目标文件，报告 `incompatible header`，未计入成功检查。独立检查结果来自 Nanoda。
