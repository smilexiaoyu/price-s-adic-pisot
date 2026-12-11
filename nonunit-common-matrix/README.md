# Pure discrete spectrum of S-adic shifts with a common irreducible Pisot matrix

The non-unimodular theorem, including both one-sided and two-sided shifts, is
`Nonunit.pureDiscreteConjecture`. The argument yields a statement with no
determinant restriction, `Nonunit.all_directives`. A separately written target
importing Mathlib alone is proved by `Review.verified : Review.Claim`.

## Read the statement first

1. [Review/Statement.lean](Review/Statement.lean) defines the substitutions,
   legal windows, both shifts, invariant probability and the Koopman condition
   directly in Mathlib. It has no project imports.
2. [Review/Proof.lean](Review/Proof.lean) identifies the prefix products,
   transfers uniqueness, removes the zero function from the generators and
   proves that every nonzero eigenfunction has a unit-modulus eigenvalue.
3. [Nonunit/Target.lean](Nonunit/Target.lean) states the non-unimodular problem
   with an indexed family. [Nonunit/Complete.lean](Nonunit/Complete.lean)
   proves it. [Nonunit/Directive.lean](Nonunit/Directive.lean) accepts an
   arbitrary sequence of list substitutions directly.
4. [Proof guide in Chinese](docs/Proof-ZH.md) · [PDF](docs/Nonunit-Common-Matrix-Proof-ZH.pdf)
   · [Verification report](verification/REPORT-ZH.md) · [Source provenance](PROVENANCE.md).

For any positive alphabet size and any infinite sequence of substitutions,
suppose the number of occurrences of letter $i$ in the image of $j$ is the
same $M_{ij}$ at every level. Suppose some positive power of $M$ has all
entries positive. Its characteristic polynomial must be irreducible over
$\mathbb Q$, with a real root $\beta>1$ and every other root of modulus less
than one. In particular this covers $|\det M|>1$, of either sign.

The language consists of all factors of images of single letters under finite
prefix products, acting from right to left. The two shifts on the corresponding
spaces of legal sequences each admit exactly one invariant probability.
For that probability, the closed complex linear span of nonzero eigenfunctions
of the Koopman operator is all of $L^2$. There is no recurrence assumption on
the directive. A fixed matrix bounds the lengths of all images and hence the
number of distinct substitutions. The hypotheses already imply a nonzero
determinant.

The proof does not construct a specific real and p-adic geometric conjugacy or
a tiling, and does not assert the result for variable incidence matrices.
This is a standalone formalization. It has not been submitted to PaperLib.

## Proof dependencies

| Step | Lean files in `Nonunit/` |
| --- | --- |
| Primitive growth, word discrepancy, powers and Perron lengths | `Base`, `Perron`, `Unary` |
| Cut a match, bound the set of displacements, compare two identical finite hit tables | `Matches`, `Pool`, `Uniform` |
| Round a high-level vector, push forward by an integral matrix power, place matching words in a grid | `Returns`, `Placement`, `Gaps` |
| Iterate disjoint grid blocks and obtain mean returns and unique ergodicity | `Mean`, `Bohr`, `Unique` |
| Approximate localized weighted averages by character averages, then pass to full complex L² | `Fourier`, `Density`, `Koopman`, `Pure` |
| Transfer to both shifts and quantify over all directives | `Systems`, `Complete`, `Directive` |
| Two distinct substitutions, determinant two, arbitrary order | `Example` |

The finite-table step uses the stationary overlap theorem
`PaperLib.Pisot.Native.exists_common_descendant_of_overlap` on a single
finite product. The necessary source modules for that proof are included.
For every directive and starting level a prefix of bounded length works
simultaneously for the relevant overlaps. The bound is uniform. The prefix
can depend on both the directive and the level.

## Reproduction

The pinned toolchain is Lean 4.36.0. The manifest fixes Mathlib at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use an Elan installation with
Git, the Mathlib cache and Python 3.9 or later. From the unpacked project
root, the normal Lake route is

```sh
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true AuditAll.lean
lake env lean -DwarningAsError=true ReviewAudit.lean
```

For the explicit clean build, choose a **nonexistent** output directory outside
the source tree. The next commands use the dependency environment populated by
Lake. Each project module is recompiled from its own source. The main proof has
228 modules. Three additional modules build the direct entry point, example
and umbrella. Two more build the review statement and its proof. Three audit
files are elaborated separately. The large proof exports can be regenerated.

```sh
OUT="$PWD/../nonunit-replay"
lake env python3 scripts/rebuild.py "$OUT" 2
lake env python3 scripts/supplement.py "$OUT"
lake env python3 scripts/review.py "$OUT"
cd "$OUT"
lake check --paranoid --json --from-export="$PWD/proof.ndjson"
lake check --paranoid --json --from-export="$PWD/review.ndjson"
con-leche --verified --jobs=2 extension.ndjson
con-ron --verified --jobs=2 extension.ndjson
```

The sandboxed commands require a suitable Linux host with bubblewrap.
The recorded run used macOS with a trusted local toolchain. Lake's sandbox
was disabled. A check using `--from-export` validates the selected proof
export, without authenticating the source or validating the interpretation
of the theorem. Independent review should start at `Review/Statement.lean`,
then rebuild from sources and use isolated checking.

For the recorded macOS review run, `con-leche --verified --jobs=2 review.ndjson`
was run separately and `scripts/review_checks.py` drove the other five checks.
The script requires an explicit trusted-local-build flag. Source manifests
and the raw logs are under `verification/`. If two exports differ, use
`python3 scripts/compare.py first.ndjson second.ndjson` as a diagnostic
and check each export with an actual kernel.
