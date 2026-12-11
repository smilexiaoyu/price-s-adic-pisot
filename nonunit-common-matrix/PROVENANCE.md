# Source boundary and version pins

This is a separate development for the common-matrix problem. The distribution
contains the local dependency closure and the independent review statement.
The original projects and repositories have been left in place.

| Directory | Origin |
| --- | --- |
| `Price/` | 88 files from the supplied `PRICE-Lean-20261211-revised.zip` |
| `CommonMatrix/` | 8 files from the earlier `CommonMatrix-Sadic-Pisot-20261211.zip` |
| `PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/` | 113 source dependencies of the stationary result from the user's [formal-papers fork](https://github.com/smilexiaoyu/formal-papers/tree/9d6889d99f343e5644fd6a6493890c49bdd26c9e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution) |
| `Nonunit/` | 21 files for this development, including adaptations of the earlier growth, spectral contraction, balance and symbolic factor arguments in `Base.lean` and `Systems.lean` |
| `Review/` | Two files giving an independently specified Mathlib target and the transfer proof |
| Project root | `Nonunit.lean` umbrella, three audit entry points, pinned project configuration, review scripts and documentation |

The stationary source revision is
`9d6889d99f343e5644fd6a6493890c49bdd26c9e`, from the branch
`prove/hollander-solomyak` of `smilexiaoyu/formal-papers`. The vendored
module names preserve their existing namespace. Their presence in the
archive makes no representation about upstream acceptance. The Apache 2.0
license text and existing source headers are preserved.

Source archive hashes, SHA-256

```text
92e89588b0e7f1a315f707a8d48f82ae655123c8cb10eeff00bb794e8dbcf6b8  PRICE-Lean-20261211-revised.zip
b4f2b74fda4404d0f21c8044fa6649fd4941e22b2ee5dbc0f5908c83d801cf02  CommonMatrix-Sadic-Pisot-20261211.zip
```

`verification/base.sha256`, `verification/native.sha256`,
`verification/new.sha256`, `verification/extras.sha256` and
`verification/review-sources.sha256` record the inputs. `SHA256SUMS` covers
the full unpacked distribution apart from itself.

The new work was developed with ChatGPT and checked on the user's Mac.
No subagent or Codex CLI worker was used in this stage. Only the stated
projects and the Lean / Mathlib dependency stack are required. Claims here
concern the included formal statements. Historical priority and external
peer review are outside the scope of the checks.
