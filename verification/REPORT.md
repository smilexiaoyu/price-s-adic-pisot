# 共同矩阵 S-adic Pisot 形式化：验证报告

日期：2026-12-11。

## 结果与精确范围

最终声明 `CommonMatrix.pureDiscreteConjecture` 与
`CommonMatrix.PisotFamily.torus_realizations` 已从交付源码重建，并通过下列六项完整证明导出检查。

假设是：有限字母表至少含两个字母；有限非空代换族具有相同列计数关联矩阵；该矩阵本原、幺模且满足不可约 Pisot 特征多项式条件。结论对每一条无限指令成立：实际单向、双向符号移位各有唯一不变概率和完整复 L² 纯离散谱，并与同一个 Haar 环面平移可测同构。

## 环境与源码重建

- 实际 Lean：`Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`。
- 项目固定的 Mathlib 提交：`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，即 `v4.36.0` 标签。
- 交付包含 111 份 Lean 源文件：110 个项目模块与 `Audit.lean`。
- 新增 `CommonMatrix/` 模块 19 个，共 2,060 行。
- 原 PRICE 的 89 个模块及原 `Price.lean` 均与所提供归档逐字节一致。
- 先在空编译目录中重建最终定理的 108 模块依赖链，再补充重建原 `Price.Unique` 与 `Price` umbrella，共 110 个模块，全部退出码为 0。
- 每个模块均使用 `lean -j1 -DwarningAsError=true`，不使用旧项目的 `Price` 或 `CommonMatrix` 编译产物。复用的只有已安装工具链及外部依赖缓存。
- 编译累计用时：813.96 秒；各模块命令、时长、源码及产物哈希见 `build-receipt.json`。

`source-sha256.json` 包含交付 Lean 文件的 SHA-256。
`build-receipt.json` 包含实际重建输入与输出哈希。
导出检查回执中的 `source_manifest_sha256` 字段记录的是整个 `build-receipt.json` 的 SHA-256；该文件内含源码清单。

## 公理审计

两个最终声明及关键桥接的传递公理依赖均只有：

```text
propext
Classical.choice
Quot.sound
```

它们是本项目允许的 Lean 标准基础公理，不是新加入的数学猜想。最终依赖中没有 `sorryAx`。本地源文件词法扫描也未发现 `sorry`、`admit`、新增 `axiom` 或被扫描的证明逃逸标记；词法扫描仅是补充检查。

`axioms.txt` 同时打印最终类型、原始假设结构、Pisot 条件及实际 `PureSystem`、`DiscreteSpectrum` 定义，便于核对数学语义。

## 完整导出复核

实际执行了：

```text
lake check --paranoid --json --from-export=proof.ndjson --inadvisably-no-sandbox
```

| 检查器 | 最终结果 |
|---|---|
| Lean paranoid | 接受完整导出 |
| lean4lean | 接受完整导出 |
| nanoda | 接受完整导出 |
| con-leche | 接受完整导出 |
| con-ron | 接受完整导出 |
| Lean default | 接受完整导出 |

整条导出及检查流程退出码：**0**。lean4lean 报告检查了 **55,776 个声明**。原始输出完整保存在 `paranoid-check.log`。

导出证明大小：**396,590,519 字节**。

导出 SHA-256：

```text
e2aeb04e346fbf8607603c83e09bf0df8bf896c362ebda958cb907a85414809a
```

构建回执 SHA-256：

```text
0cc5a0841050a4878aa252458083d45ad47989d65e1a6152a3942af832a73e0f
```

导出与六项检查累计用时：929.416 秒。

## 检查的边界

本次在 Mac 上使用了 `--inadvisably-no-sandbox`。原始日志保留了工具的警告，因此本报告**不声称完成沙箱隔离的全流程验证**。上述六项结果是该执行环境中检查器对所记录导出文件的接受。

Lean 工具链和整个 Mathlib 没有在本次任务中从零重新编译。全部本地证明模块已从源码重建；最后导出的实际传递声明依赖已经交给上述检查器。标准网络安装命令列在 README 中，本次实际采用的是已有依赖缓存。

另一次只读子代理审查核对了声明含义、量词、非空性、原点选择、质量不等式方向及可测同构的真实结构，未发现语义弱化或新桥接循环前提。这不是外部数学家的同行评审；详见 `semantic-review.md`。开发阶段的异常检查尝试及补救记录在 `development-notes.md`。

本次没有提交或合并 PaperLib PR，也不作数学优先权或学界已认可的声明。精确成果是上述共同矩阵条件下的完整形式化定理。
