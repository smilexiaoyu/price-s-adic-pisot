# 共同矩阵 S-adic Pisot 系统的几何共轭与铺砌

**LiuLiuMath · 2026-12-11 · 复验版**

[中文论文](paper/Prism-ZH.pdf) · [English manuscript](paper/Prism-EN.pdf) · [Review questions and source index](REVIEW.md) · [Linux run](linux/RESULTS.md)

建议先读中文第 13 页。第 8 页推论 C 核对 [AMS §6.1](https://arxiv.org/pdf/1301.7316#page=14) 的单向几何映射。第 9–12 页将混合格铺砌转到 [Minervino–Thuswaldner](https://www.numdam.org/articles/10.5802/aif.2884/) 的完整表示空间。第 11 页式 (10) 证明高度恰好越零一次。第 12 页式 (11) 判断每一块的细分归属。

**结论范围**　共同本原不可约 Pisot 矩阵，字母数至少为二，指令任意。幺模原问题本来就允许任意指令。非幺模常值指令给出经典猜想 9.3 的自复制铺砌结论。非恒定指令下各尾序列共用旋转及阶梯平移集，瓦片逐层变化，每一层几乎处处覆盖一次，相邻层之间精确细分。第 6 节起的模型识别和阶梯铺砌证明属于书面论证。全文未推广到变矩阵。

## 两种复验

请从新解压的 `Prism-Verification` 根目录运行。Python 3.10 或更新版本即可检查本包中的记录，使用标准库，无须联网。

```sh
python3 verify.py
```

该命令核对包内文件清单、原版源码清单、导入图、编译顺序、265 个编译对象的记录、九项依赖版本、三份审计输出、证明导出摘要与检查器记录。文件清单可以发现内容变化，本身没有第三方签名。若手边已有三份原始导出，可另用 `python3 verify.py --exports /path/to/exports` 实际重算其哈希。

若要从源码重新验证，请在 Linux 上准备 Git、Python、Lean 4.36.0 官方工具链及可用的 bubblewrap。需要支持非特权用户命名空间，工具链需含 `leanexport` 和六个检查器。推荐通过 elan 预装 `leanprover/lean4:v4.36.0`。在线方式会使用 Lake 下载锁定的第三方库与 Mathlib 缓存。

```sh
python3 rebuild.py ../prism-fresh --paranoid
```

已有完整、可信且匹配版本的外部依赖工作树与编译缓存时，可以改用下面的命令。路径指向包含 `mathlib`、`batteries` 等九个 Git 工作树的包目录。目标文件夹必须尚不存在，且位于复验包外。

```sh
python3 rebuild.py ../prism-offline --cache /path/to/.lake/packages --jobs 2 --paranoid
```

重建脚本在源码外创建对象、日志与三份导出文件，总计仅导出就约 1.40 GB。省略 `--paranoid` 时仍然编译、审计、导出并核对 SHA-256，省去沙箱回放。请保留所有差异日志。公共脚本是本次 Linux 执行步骤的便携实现。实际运行使用 `linux/build.sh` 及该目录所列的回放脚本。两者的缓存准备方式不同。记录中的执行时间来自本次运行。已有的外部依赖没有在本次全部从头编译。

## Independent reproduction

Start from a clean extraction. Use `python3 verify.py` to validate the records without Lean. Use `python3 rebuild.py ../prism-fresh --paranoid` for a fresh source build, three axiom audits, byte comparisons of three regenerated proof exports, and six sandboxed checks per export. A new directory outside the bundle is required. Use the `--cache` variant above for trusted, prebuilt dependencies already available at the locked Git revisions. The portable driver verifies the commits and prevents local project roots from appearing in the dependency path. Trust in external binaries and the toolchain remains part of the build boundary. Any fresh export mismatch stops the driver before its replay.

The actual Debian run used the recorded shell scripts and a staged, hashed cache. The portable Python driver was prepared for reviewers after that run. See [the evidence index](linux/RESULTS.md) for commands, timings, root names and the distinction between compiling modules, auditing statements and replaying exported proof terms. The independent reviewers’ questions are in [REVIEW.md](REVIEW.md).

## Contents and provenance

- `project/` preserves the original 315-file set. All Lean sources, dependency locks, the [license](project/LICENSE) and earlier macOS records are byte-identical to the original package. Only one sentence in the [source provenance](project/PROVENANCE.md) was removed during editorial revision. Its manifest entry was refreshed. The original manifest is retained at `linux/evidence/original-project.sha256` for comparison. Those records include a prior unsandboxed run. The separate `linux/` folder documents the new Linux run.
- `linux/evidence/` contains the direct logs and the inventory of external artifacts. `linux/logs/` contains all three audit outputs. The raw proof exports and binary caches are omitted to keep the download small. The driver regenerates proof exports.
- `paper/` contains both 15-page PDFs and their XeLaTeX source. Copy that directory to a separate build folder before recompiling. With a full TeX Live installation, Latin Modern, Noto Serif CJK SC and Noto Sans CJK SC, run `xelatex -halt-on-error Prism-ZH.tex` and `xelatex -halt-on-error Prism-EN.tex` twice each. The papers use project attribution only.
- `SHA256SUMS` covers the released files except itself. The repository PDFs were re-typeset using Tectonic 0.17.0 with the same manuscript text and Latin Modern and Noto CJK fonts (local font paths selected in temporary build copies). Both have 15 pages and match the separately distributed PDFs page by page after Unicode and whitespace normalization of extracted text. Their binary hashes differ. The internal file list is an integrity record, with no external signature.

The original archive SHA-256 was `6ec5aea42f7a642544653a9d1aeddbd039f7237a412ec1596dd9bad58c8c5db3`. The historical project manifest SHA-256 is `bb4eae9cae3e2f299ea3fb9eb9d2d65d32f083232d8bf9842675eb2fad5e075a`. The current manifest is checked against that historical manifest by `verify.py`; the only permitted content difference is `PROVENANCE.md`. The Linux execution scripts and raw logs remain unchanged. For a new build, use `rebuild.py`.

