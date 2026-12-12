# 有界变幂 S-adic Pisot 系统的纯离散谱

给定有限字母表、至少两个字母及本原的非负整数不可约 Pisot 矩阵 M。若每个代换的列计数矩阵为 M 的某个正幂，且幂次有共同上界 Q，则原双向合法移位有唯一不变概率，并在该测度下具有纯离散谱。层层可任意排列。不假定周期性、指令复现、PRICE、重合或某种词代换分解。结论覆盖非幺模情形，也覆盖幺模情形。

先读 [中文证明](Proof-ZH.md) 和 [主声明](Powers/Main.lean)，再看 [任意有限字母表版本](Powers/Alphabet.lean)、[实际构建及审计](evidence/audit.log) 和 [独立有限证书](regression/README.zh.md)。本文不主张几何共轭或铺砌。

## 验收入口

| 声明 | 精确含义 |
|---|---|
| `Powers.nonunit_bounded_powers` | 在 Fin n 上逐项列出原问题的假设、指数序列、非擦除和行列式约束，从这些数据推出 `Price.PureSystem (Price.Directive.shift σ 0)` |
| `Powers.spectrum` | 每步仅需存在一个允许的幂次。非奇异性和非擦除自动成立 |
| `Powers.finite_alphabet` | 任意有限离散类型 A，按原类型上的语言及移位给出相同结论 |
| `Powers.uniform_all` | 先固定 M、Q，后量化所有指令和起点。存在一个受累计指数上界控制的实际切口，命中全部池内正长重叠 |
| `Powers.one`、`Powers.two` | 共同矩阵的双向结论，以及任意 M 与 M² 切换 |
| `Powers.Regression.switching` | 指定二字母代换对的任意无限切换 |
| `Powers.Regression.no_split`、`determinants` | 不存在两条 M 代换的分解，两个行列式为 2 和 4 |

`Price.Directive.space` 遍历全部整数起点和自然数长度。`Price.PureSystem` 对所有不变概率给出唯一性，`Price.DiscreteSpectrum` 要求复 L² 的 Koopman 特征向量张成稠密子空间。审计文件直接打印这些定义。代码内部的辅助共同矩阵代换由非负性构造，只用于取得矩阵数据。真正的后代和所有词切口均按输入代换计算。

## 最小复验

在包的根目录使用 Python 3.9 或更高版本。第一条命令不需要 Lean，核对文件清单、实际源码与两份构建记录的哈希、13 份公理报告，并重跑二次域证书。

```bash
python3 check.py
```

如本机已有锁定依赖的 Lake 环境，完整重建只需一条命令。输出目录必须是未使用过的路径。

```bash
lake env python3 verify.py ../powers-fresh
```

首次安装依赖时，先在包的根目录运行下列命令。需要 Elan 和网络。依赖由随包的 `lean-toolchain`、`lakefile.toml` 与 `lake-manifest.json` 固定。

```bash
lake exe cache get
```

也可直接使用已有的 Lean 4.36.0 外部缓存。将 `LEAN_PATH` 设为锁定的九个包各自的 `.lake/build/lib/lean` 目录，以冒号连接。复验脚本仅保留绝对路径中含 `/packages/` 的外部缓存目录，并在其前放入新建输出目录。执行 `python3 verify.py ../powers-fresh`。可通过环境变量 `JOBS=2` 减少并行数。脚本按顺序运行两阶段，使用 `lean -j2 -DwarningAsError=true`。日志位于所选目录的 `base.log` 和 `audit.log`。不要把已有工程的项目输出放进依赖搜索路径。

## 实际复验范围

**通过。** 从不存在的输出目录构建全部 240 个项目内 Lean 文件（230 个基线、10 个新增），编译与审计进程的退出码均为 0。13 项公理审计仅出现 `propext`、`Classical.choice`、`Quot.sound`。源码扫描未发现 `sorry`、`admit`、`axiom`、`native_decide`、`sorryAx` 或 `ofReduceBool`。有限池 68 个状态的四层证书在两种环境中重算一致。

本次在 macOS arm64、Lean 4.36.0（611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9）上运行。Mathlib 为 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。对照清单核对了全部九个外部依赖的 Git 提交。复用了其缓存。没有重新编译 Lean 或 Mathlib。

实际使用独立目录与预设外部 `LEAN_PATH`，按下列等价的分阶段命令执行。结果见 [第一阶段](evidence/base.log) 和 [第二阶段及公理打印](evidence/audit.log)。第一阶段日志只将首行机器专属路径替换为说明。第二阶段使用原始日志核对搜索路径、工具链和已完成的全部源码哈希。

```bash
python3 fresh.py ../clean Nonunit.Directive > ../clean.log 2>&1
python3 finish.py ../clean ../clean.log > ../finish.log 2>&1
python3 regression/overlap.py | cmp - regression/overlap.txt
```

没有执行六种独立内核回放或 Linux 复验。没有修改上游提交、推送分支或创建 PR。零依赖的 Python 有限证书用整数对精确处理二次数域，独立于 Lean 的一般证明。未获得旧有限证书原件，故本包给出针对同一代换对的独立重算和明确的状态范围，不主张旧文件哈希、编号或状态数相同。

## 复用与新增

基线为 [Prism PR #4 的指定提交](https://github.com/smilexiaoyu/price-s-adic-pisot/tree/464c51b1c25b05bbb07331b8f6670e20ea016559/Prism-Verification/project)。只收录本证明的导入闭包。230 个原有 Lean 文件逐字节保留，其中 Price 88、CommonMatrix 8、PaperLib 113、Nonunit 21。保留原许可、工具链与依赖清单。单独工程的 Lake 目标改为 Powers，原配置和历史来源说明另存于 evidence。历史说明中的 Adic 几何模块无须导入。新增模块采用并改写相应基线证明，保留的通用结论均从原模块导入。

| 新增文件（Powers/） | 内容与对应基线 |
|---|---|
| Levels | 实际层级、累计指数、长度上界与首次跨越，改写 Nonunit.Base 的语言论证 |
| Balance | 将 CommonMatrix.UniformBalance 的残段估计改成按严格递增指数取子和 |
| Frame | 用 Nonunit.Perron、Pool、Matches 转移矩阵性质并控制真实前缀 |
| Uniform | 用 Nonunit.Uniform 的重复块分解及 PaperLib 正重叠定理，证明任意切换的统一重合 |
| Placement | 改写 Nonunit.Placement，复用 Nonunit.Returns，证明 Gaps 的实际重叠入池及精确位移 |
| Gaps | 首次跨越和超量，直接复用 Nonunit.Gaps.mean 与 Nonunit.Mean.pure |
| Main | 构造全体允许规则，给出原始数据入口和两个特例 |
| Alphabet | 将有限类型重标为 Fin n，向原始字母表拉回匹配窗口 |
| Regression | 复用 Nonunit.Example 的矩阵验证，处理不可拆分的平方幂代换及任意切换 |
| Audit | 打印声明、基线定义及公理依赖 |

[2019 年猜想 3.5 反例 PR #1](https://github.com/smilexiaoyu/s-adic-pisot-counterexample/pull/1) 的[原书面稿](https://github.com/smilexiaoyu/s-adic-pisot-counterexample/blob/263c7b5abffb309491efbb5004d0ebb5a8339500/Sadic-Pisot.tex)使用无界的幺模幂。其谱论结论来自书面论证，形式化入口针对铺砌。详细对照见中文证明末节。
