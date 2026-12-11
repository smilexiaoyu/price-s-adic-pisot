# 非幺模共同矩阵型 S-adic Pisot 纯离散谱命题

**形式化核验记录 · 2026 年 12 月 11 日**

## 1. 命题边界

任取正整数字母数 $d$ 及无限代换序列。各层的关联矩阵按列记录字母计数，并且等于同一个 $M$。假设 $M$ 的某个正次幂逐项为正，特征多项式在有理数域不可约，有实根 $\beta>1$，其他复根的模均小于一。

目标非幺模情形要求 $|\det M|>1$。两个符号空间分别由所有有限窗口合法的双向序列与单向序列组成。两个左移各自存在唯一不变概率，且复 $L^2$ 的非零 Koopman 特征函数张成稠密子空间。指令顺序任意，结论没有额外的回归、平衡、重合或测度假设。

直接入口对行列式不加限制。不可约性和扩张根推出行列式非零，固定矩阵的列和推出只有有限种规则。单字母情形单独处理。没有形式化指定的实数与 $p$ 进几何模型、铺砌或不同矩阵之间的任意切换。

| 复核目标 | Lean 入口 |
| --- | --- |
| 明确含非幺模条件的命题与证明 | `Nonunit.PureDiscreteConjecture` 和 `Nonunit.pureDiscreteConjecture` |
| 无行列式限制的直接指令版本 | `Nonunit.all_directives` |
| 独立定义的命题和证明 | `Review.verified : Review.Claim` |
| 行列式为 2 的两条不同规则，任意顺序 | `Nonunit.Example.all_orders` |

建议先查看 `Review/Statement.lean`。这份文件仅依赖 Mathlib，自己构造代换积、有限窗口条件和两个移位。它把所有不变概率的唯一性单独写成存在唯一量词，并对每个不变概率要求非零特征函数、模一特征值和全空间稠密性。`Review/Proof.lean` 用归纳证明两种代换积相等，再用等距性和线性张成证明谱条件。此项独立性指目标定义独立，数学证明复用同一主证明。

## 2. 构建及检查

使用 Mac 上的 Lean 4.36.0，编译器提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`，Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。采用与现有 PaperLib 环境相容的固定版本。项目单列目录，复用 Mathlib 的构建缓存。Lake 读取了项目配置与锁文件。实际全量重建使用附带的 Python 脚本按依赖顺序直接调用 `lean -j2 -DwarningAsError=true`。

- 首次构建在已编译基础库上重新编译本次主证明的 19 个模块，之后补充直接入口、例子和汇总模块。
- 空目录重建共 228 个主证明相关模块，其中 88 个 Price、8 个 CommonMatrix、113 个单代换依赖和 19 个本次主证明模块。另编译直接入口、例子、汇总模块及两份独立核对模块。共 233 个模块，另有 3 份核查文件，共 236 份 Lean 源码。
- 这轮没有使用子代理。工程内没有新的公理声明，静态检查未检出 `sorry`、`admit`、`native_decide`、`megatheorem` 等占位或绕过标记。`#print axioms` 对两个主入口及独立核对定理给出的集合均为 `propext`、`Classical.choice`、`Quot.sound`。
- 单代换重合定理 `PaperLib.Pisot.Native.exists_common_descendant_of_overlap` 有完整源码，已一并重编译并做公理核查。其来源是项目方自己的 formal-papers 分支，具体提交和源清单见 `PROVENANCE.md`。

| 导出内容 | 直接核验范围 | 原始记录 |
| --- | --- | --- |
| 首次主证明，含 `pureDiscreteConjecture`、`nonsingular` | Lake paranoid 六项通过，退出码 0 | `paranoid.log`、`check.exit` |
| 首次补充导出，含直接入口及例子 | con-leche、con-ron 的 verified 模式均通过 | `ext-leche.log`、`ext-ron.log` |
| 重建主证明 | con-leche 的 verified 模式通过 | `clean/checked-main.log` |
| 重建补充导出 | 重新编译、公理核查、结构比对 | `clean/supplement.json`、`clean/extension.compare.json` |
| 重建后独立目标 `Review.verified` | 六项分开执行，全部通过 | `clean/review-checks.log`、`clean/review-leche.log`、`clean/review-*.log` 和退出码 |

六项为 Lean 默认内核、Lean paranoid、lean4lean、nanoda、con-leche 及 con-ron。独立目标的五项由 `scripts/review_checks.py` 调用，con-leche 另行运行。部分检查器成功时不打印文字，退出码在对应日志中。并发写入导致独立核对开始行有交错，结束行和进程退出码分别保留。`clean/review-axioms.log` 写明了独立目标及公理。

**信任边界。** macOS 环境没有 Linux 的 bubblewrap 隔离。Lake 对本地导出使用了 `--inadvisably-no-sandbox`，原始警告保留。结果说明这些检查器接受了对应的导出文件。它们不能认证本地工具链和源文件之间的可信关系，不能替代隔离重建、人工核对命题或同行评审。压缩包提供全部项目源码与检查记录，大型导出可按 README 重新生成。

## 3. 两次导出为何不同

重建的 19 个新主模块二进制对象与首次构建逐一同哈希，两份公理核查日志也分别逐字节一致。单代换依赖经源码重新编译后，其编译对象不同。两个主证明导出的前 7,451,665 行相同，第一处差异是 `MefAffine` 模块 `linearInflation` 内部辅助证明的编号。重建的依赖中另多出一个私有辅助定理。

诊断脚本取两份导出的相同前缀为共享标识，对后续表达式中的名称、层级及引用展开并计算结构摘要。主证明及补充导出均未发现公开声明的增减或类型改变。两份比较均发现 5 条同名私有声明的类型摘要不同，15 条同名声明的值摘要不同，其中 10 条属于公开声明。六个目标声明的类型及证明项摘要在其各自的比较中一致。此方法按名称引用常量，不能由根声明摘要一致推出所有依赖证明体一致，也不能直接认定差异全是重命名。

因此分别报告各次导出及其核验结果，不将首次核验自动归于新导出。`clean/comparison.log` 保留逐字节比较，`clean/proof.compare.json` 与 `clean/extension.compare.json` 保留结构比较。各文件的 SHA-256 如下。

```text
2a2f141acfd96e487cd8a4a1cff83eba92cc1c88f5c94034830034a57ffa6b30  first/proof.ndjson
ce00ce9b2e2cb40470b7a9f990b7e1ed2ab8a097106a8c82051616436fbc7663  first/extension.ndjson
f014a05d42aa40fbccdc57933c16b9817517a36132ce59a91fdd8a0eea21b9a3  clean/proof.ndjson
7c53c4cf8a26fcc27bec5edb20136332c0376ac4a8f448b3451bbc6f6e89aace  clean/extension.ndjson
870df6cea56b2976bfbc10c720c306f51c9e764566c3753b28bf12fb76149bef  clean/review.ndjson
```

## 4. 复现

解压后可用 `shasum -a 256 -c SHA256SUMS` 核验包内文件，`python3 scripts/evidence.py` 核对记录与源码的一致性。两条命令均不会重新证明定理。重新运行 Lean、重新导出和在支持 bubblewrap 的 Linux 主机复验的命令见根目录 `README.md`。
