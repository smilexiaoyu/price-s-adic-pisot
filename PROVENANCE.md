# Source provenance

## Supplied foundation

The PRICE sources were taken from the user-supplied archive
`PRICE-Lean-20261211-revised.zip`.

Archive SHA-256:

```text
92e89588b0e7f1a315f707a8d48f82ae655123c8cb10eeff00bb794e8dbcf6b8
```

The 91 Lean files of that archive were compared with its source manifest and
with the original compiled-source tree before this development. No mismatch
was found. The release includes all 89 `Price/` source modules and the original
`Price.lean` umbrella. Their contents are unchanged. `Audit.lean` in this
release is a new audit of the new target.

The new mathematical development is under `CommonMatrix/`. The final
dependency cone contains 19 new modules, the 88 supplied PRICE modules and
the new `CommonMatrix.lean` umbrella: 108 compiled modules in the final theorem
dependency cone. The original `Price.Unique` module and `Price` umbrella are
also shipped and compiled, making 110 compiled project modules in the complete
release rebuild.

No source from an additional Pisot formalization project is imported by this
development. The local imports resolve only to `CommonMatrix`, the supplied
`Price` sources and the standard Lean/Mathlib dependency environment. This is
a statement about the observed source boundary, not a claim of worldwide
mathematical priority.

The original PRICE project and its existing GitHub repositories were not
modified. Work and verification used a separate project directory and reused
the installed toolchain and dependency cache.

## Tool assistance

Proof development used this assistant and sequentially assigned agents,
including a Mac Codex CLI worker configured as `gpt-6.2-astra` with `xhigh`
reasoning. There was at most one concurrent worker. The agents and root
assistant wrote separate modules. A final read-only agent audit was run after
the Mac worker exited. The root assistant independently
read the final hypotheses, spectrum and measured-isomorphism definitions,
algebraic and symbolic bridge, compact graph, volume transfer and the final
proof, and initiated a fresh source rebuild.

Statements about compilation and checker outcomes are supported by the
included verification receipts. Their scope, including sandbox isolation,
is recorded there. Tool assistance is not an attribution of mathematical
authorship, nor an external peer review.

## Public problem statement

The common-matrix measurable-conjugacy question appears in §6.1 of:

Pierre Arnoux, Masahiro Mizutani and Tarek Sellami,
*Random product of substitutions with the same incidence matrix*,
arXiv:1301.7316, <https://arxiv.org/abs/1301.7316>.

This reference identifies the historical problem and the meaning of its
target. The new Lean argument uses the supplied PRICE proof and the new
modules listed above.

## What is checked

The final proof roots are:

```text
CommonMatrix.pureDiscreteConjecture
CommonMatrix.PisotFamily.torus_realizations
```

The full transitive declaration dependency cone is exported for kernel
checking. Its expected foundational axioms are `propext`, `Classical.choice`
and `Quot.sound`. No additional conjecture is installed as a new axiom.

The dependency cache is reused. The Lean compiler and all of Mathlib are not
rebuilt from their own source in this delivery. Source reconstruction and
verification of those external foundations are separate reproducibility
tasks from rebuilding this project's complete local proof dependency cone.
