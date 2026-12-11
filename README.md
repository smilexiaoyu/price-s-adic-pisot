# S-adic Pisot：PRICE 与共同关联矩阵定理

## 最新成果：共同矩阵 S-adic Pisot 系统的几何共轭与铺砌

**2026-12-11 · Lean 4.36.0 · 独立复验包**

在固定本原、不可约 Pisot 关联矩阵、字母数至少为二的条件下，允许代换字的顺序任意变化，无行列式单位限制。形式化结果给出单侧和双侧符号实现、实数与非阿基米德混合几何、可测共轭、基本域及瓦片体积。经典模型的精确识别、阶梯铺砌与相邻层细分由论文书面证明承担；不声称这些新增书面推导已经形式化，也不推广到任意变矩阵系统。

[中文论文](Prism-Verification/paper/Prism-ZH.pdf) · [English manuscript](Prism-Verification/paper/Prism-EN.pdf) · [LaTeX source](Prism-Verification/paper/) · [Lean theorem Prism.full](Prism-Verification/project/Adic/Full.lean) · [完整独立复验包](Prism-Verification/) · [Linux 核验记录](Prism-Verification/linux/RESULTS.md)

记录显示：Debian 13 / Lean 4.36.0，265 个本地 Lean 文件从源码构建，19 项公理审计，三份导出摘要与 macOS 一致，六种检查器共 18 次沙箱回放通过。依赖缓存按锁定版本复用；未从源码重新编译整个工具链或 Mathlib。

```sh
cd Prism-Verification
python3 verify.py
# Linux 独立重建（需匹配工具链与 bubblewrap）
python3 rebuild.py ../prism-fresh --paranoid
```

独立复验包包含完整源码、论文、审阅指南和历史证据；作为独立项目使用，不改变此前各阶段的 Lean 源码及构建配置。

---

以下保留此前两项相互衔接的形式化定理及说明（Lean 4.36.0）。

| 结果 | 定理入口 | 范围 |
|---|---|---|
| PRICE / PRIC | [Price.Directive.price_s_adic_pisot](Price/Main.lean) | 幺模、满足 PRICE / PRIC 条件的变矩阵指令 |
| 共同关联矩阵型 | [CommonMatrix.pureDiscreteConjecture](CommonMatrix/Complete.lean) | 本原幺模不可约 Pisot 共同矩阵；任意指令，包括非回归情形 |
| 共同矩阵环面实现 | [CommonMatrix.PisotFamily.torus_realizations](CommonMatrix/Complete.lean) | 单侧及双侧系统与同一 Haar 环面平移可测共轭 |

共同矩阵定理新增 19 个子模块。原 PRICE 证明源文件未改变。完整的共同矩阵[说明](COMMON_MATRIX.md)、[中文证明导读](PROOF_GUIDE_ZH.md)、[来源记录](PROVENANCE.md)和[验证报告](verification/REPORT.md)单独保存。新旧公理审计分别为 `CommonMatrixAudit.lean` 和 `Audit.lean`。共同矩阵独立交付版本已完成 110 模块空目录重建和六项内核导出检查（macOS 无沙箱）；合并后的仓库配置仍需独立 Lake 构建。原 PRICE PR 的历史核验记录不作改写。

---

# 幺模 PRICE 型 S-adic Pisot 猜想的 Lean 证明

2026-12-11 · Lean 4.36.0 · 独立核验包

本包给出任意有限字母表大小 d ≥ 2 的形式化证明。核查目标时，建议先读 [展开的假设与结论](Price/Statement.lean)，再读 [完整定理](Price/Main.lean)，最后核对 [指令序列](Price/Directive.lean) 与 [谱定义](Price/Spectrum.lean)。中文导读的页脚列出对应模块。正文中的模块简写都在 `Price/` 下。

## 精确范围

记 M[s,t) 为按列计数的关联矩阵积。以 s 和长度 m 调用 `mat σ s m` 即 M[s,s+m)。语言取任一深度字母像的所有有限因子。所有代换非擦除且矩阵行列式为 ±1。P、R、I、C 共同使用同一对严格递增的自然数列 n、ℓ。

- P 要求某个固定长度 b > 0 的后缀 M[ℓₖ−b,ℓₖ) 恒等于同一逐项正矩阵。
- R 要求从 nₖ 开始的 ℓₖ 个代换逐项重现开头的 ℓₖ 个代换。
- I 要求每个起点的所有充分长矩阵积在有理数上有不可约特征多项式。
- C 用同一常数控制所有 nₖ+ℓₖ 层语言内等长词的逐字母计数差。
- E 指某非零非负向量 v 经转置矩阵 M[0,nₖ)ᵀ 作用后，正比例归一化回到 v 的方向。

`PRIC` 把结构条件与前四项合并。`PRICE` 另加 E，并对 n、ℓ 取存在量词。这里的幺模性是定理额外明确规定的环境。文献 [1] 的定义 5.8 本身没有把幺模性写入五个字母。主定理对所有满足 PRIC 的见证成立，无须调用 E。此处不主张去掉 E 会严格扩张存在见证的序列类。

不假设重合、平铺、覆盖度一、纯离散谱、平稳性、有限代换集或 Lyapunov 指数条件。文献 [1] 猜想 3.5 只要求初始语言平衡并另列本原性、代数不可约性和复返性。本包没有从该条件推出统一返回层平衡，也不宣称证明了那个更广的版本。单字母幺模恒等代换不增长，其所有迭代字母像没有长度二因子，故采用 d ≥ 2 的非退化范围。

## 逐项核查

下表在 `Price.Directive` 命名空间内，`PureSystem` 与 `DiscreteSpectrum` 位于 `Price`。

| 入口 | 文件 | 含义 |
|---|---|---|
| `price_s_adic_pisot` | Main | PRICE 的几何与谱联合结论 |
| `PRIC.complete` | Main | 每一组 PRIC 见证及每个删除坐标都成立 |
| `pric_explicit` | Statement | 逐项列出全部假设，展开双侧复 L² 结论及唯一性 |
| `price_conjecture` | Conclusion | 直接给出 `PRICEConjecture A` 的证明 |
| `PRIC.degree_eq_one` | Conclusion | 零层字母棱柱总体积为一 |
| `PRIC.rauzy_tiling` | Tiling | 每点被覆盖，几乎处处存在唯一的字母与整数平移对 |
| `PRIC.realization` | Conclusion | 双侧系统的环面测度共轭与谱 |
| `PRIC.one_sided` | OneSide | 同一环面平移上的单侧实现与谱 |

`space σ 0` 和 `oneSpace σ` 分别由所有有限窗口合法的双侧、单侧序列构成。移位读下一字母。`flat` 是一个对齐基点的投影前缀子瓦片，删去坐标 p 使零和格对应其余坐标上的标准整数格。平移向量为其余坐标的负频率模一。`MeasuredRealization` 通过 `coreEquiv` 指定满测集间的双可测等价、保测性和动力学交织，见 `CodeCore.lean`。`PureSystem` 要求唯一不变概率及 Koopman 特征向量复线性包在整个 L² 中稠密。允许零向量出现在生成集合里不改变线性包。

### 最值得独立检查的四步

1. `Selection` 和 `LimitSystem` 在同一列嵌套切层上构造可分离整数向量的归一化高度、无有理关系的频率以及棱柱指示函数的 L¹ 极限。
2. `Records`、`Book` 和 `Join` 将有限个平移下的完整联合图案转回真实层。`Parents`、`Match`、`Separate` 和 `Compare` 控制端点假差异及探测集是否重复计数。正体积下界可以依赖固定窗口，无须跨窗口统一。
3. `Variation`、`Windows`、`Small`、`Flux` 和 `FirstOrder` 从任意大的窗口取得横向满秩。`Inflation.remove_factor` 与 `Cycles` 允许消去非零 Laurent 因子。`Frame` 将它用于相邻两个字母的交换。
4. `Obstruction` 在体积超一时构造无穷多层没有共同子边的固定重叠对。`Gap` 和 `Swap` 得出矛盾。`Tiling`、`Realization` 和 `OneSide` 完成几何、单侧与双侧结论。源码中保留了一些中间归约定理，可直接查总入口确认所有前提均已在项目内消去。

## 复现

解压后进入含 `lakefile.toml` 的目录。先核对静态文件。以下命令使用 Python 3、Git、Bash、Elan 及带 shasum 的常规环境。仓库锁定 Lean 和 mathlib 的版本标签。首次解析依赖需要网络与足够磁盘空间。请在独立环境中运行。

```bash
python3 check_release.py
lake update
lake exe cache get
bash verify-export.sh
python3 check_release.py proof.ndjson
```

`verify-export.sh` 构建本地库、重新执行审计、比较公理报告并导出 196 个根声明，最后调用 Lake 的 paranoid 检查。默认保留 Lake 沙盒，需要 Linux 上的 bubblewrap 及相应系统权限。新环境中的依赖解析或工具输出可能与本机缓存不同。若需另走一遍空目录构建，用尚不存在的输出目录运行以下命令。

```bash
lake env python3 rebuild.py independent
cmp proof-axioms.txt independent/audit.txt
cmp proof.ndjson independent/fresh.ndjson
```

`rebuild.py` 按导入图重编全部本地模块，使用 `-j1 -DwarningAsError=true`，移除根目录和本地 Lake 构建路径。它要求可在 `LEAN_PATH` 找到 Mathlib。`check_release.py proof.ndjson --exact` 会额外要求与下面记录的 Mac 导出逐字节相同。文件哈希可能随构建工具与依赖而变化，独立复现仍应做类型检查并核对定理语义。

## 本次实测与局限

- 实测为 arm64 macOS，Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。本机直接用 Lean 编译，使用已有的 Mathlib 二进制依赖缓存，未在新机器上联网重建 Mathlib 或独立认证该缓存的 Git 来源。上面的标准 Lake 联网路径为复现方案。
- `proof-sha.txt` 对应 89 个本地子模块、`Price.lean` 和 `Audit.lean`，共 91 份源码。三套本机编译目录相互比对，其中第三套从空目录重编。它们共享编译器与第三方依赖。见 `log/isolated`、`log/three` 与对应退出码。
- `proof-axioms.txt` 有 196 项。195 项仅依赖 `propext`、`Classical.choice`、`Quot.sound`，另 1 项只依赖其中两项。`log/inspect` 核对导出中的根声明、八个关键定理名和公理记录。静态脚本本身不检查证明项。
- 本次最终导出大小 306,753,221 字节，SHA-256 为 `381bab20f7e75896af061b6cfc8d2cce68735249e848f02e7281a92e9b745f17`。压缩包省去可重建的二进制依赖、编译产物和大型 NDJSON。原始 `proof.ndjson` 保存在 Mac 工作目录。
- 在 Mac 原生环境，运行 `lake check --paranoid --json --from-export=proof.ndjson --inadvisably-no-sandbox`。未开启 Linux bubblewrap 沙盒，原始日志保留了 Lake 对此的警告。`--from-export` 核查给定导出及其依赖，源码对应性另由重编与比对支持。最终导出在 Lean paranoid、lean4lean、nanoda、con-leche、con-ron 和 Lean 默认内核六项检查全部获接受，退出码为 0。原始日志见 `log/full` 和 `log/full.status`。检查器内部计数口径不同，不将这些数字当作原创定理数。
- 早期 126 项版本曾因 `Edges` 接口更新后 `Gap` 旧编译缓存未同步，在 `inside_edge` 处被拒绝。`log/mainverify` 与 `log/finalbuild` 保留该失败和两份旧导出不一致的证据。重建受影响链后，139、162、188 项中间版本依次见 `log/complete`、`log/run2`、`log/ultimate`。中间版本不能替代最终核验。
- 本证明使用 AI 协助研究及编码。尚未完成独立同行评审、官方题面对接或 PaperLib CI。请自行审查定义、定理类型与参考文献的对应关系。没有据此宣称首创、正式发表或获上游接纳。

## 文献与来源

1. V. Berthé, W. Steiner, J. M. Thuswaldner, [Geometry, dynamics, and arithmetic of S-adic shifts](https://www.numdam.org/article/AIF_2019__69_3_1347_0.pdf), Ann. Inst. Fourier 69 (2019), 1347–1409. 见猜想 3.5、定义 5.8 及引理 5.9。
2. W. Steiner, [HDR，第 30 页](https://www.irif.fr/~steiner/hdr.pdf#page=31)，明确讨论 PRICE 条件下的环面测度共轭。

## PaperLib 对接状态

`lean-toolchain` 和 `lakefile.toml` 对齐本次核查的上游 Lean 与 Mathlib v4.36.0。当前库自包含于 Price 命名空间，未导入 PaperLib。`incidence_eq_transpose` 连接本地两种计数约定，尚须用上游原生定义核对。请勿把整个研究包作为 PR 提交。

下一步按 [上游贡献说明](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md) 搜索已有声明及在审 PR，复用原生代换与谱定义，核对模块系统、命名、许可、作者及来源，补齐文献注释 JSONL，运行 `scripts/check_annotations.py`、`scripts/reverse_cone_ci.py --diff-base origin/main --execute` 和 `scripts/pre_commit.py`。研究稿、PDF、原始导出与本机日志不进入上游源码变更。此包不代表已签署 CLA 或已授权代为投稿。
