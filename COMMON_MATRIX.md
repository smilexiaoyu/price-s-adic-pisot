# Common-matrix S-adic Pisot theorem

An independent Lean development extending the supplied PRICE proof to **every
directive sequence in a finite family of substitutions with one common
primitive, unimodular, irreducible Pisot incidence matrix**. The alphabet can
have any finite cardinality at least two.

## Main results

The public import is `import CommonMatrix`.

* `CommonMatrix.pureDiscreteConjecture` proves the exact target defined in
  `CommonMatrix/Target.lean`: both the ordinary two-sided language shift and
  the ordinary one-sided language shift have a unique invariant probability
  and pure discrete Koopman spectrum on the full complex L² space.
* `CommonMatrix.PisotFamily.torus_realizations` constructs, from the same raw
  hypotheses, one common normalized frequency vector and measurable
  isomorphisms of both shifts with its Haar torus translation, for **all**
  directives. These are isomorphisms on invariant conull Borel sets.
* `CommonMatrix.FrequencyData.prism_bounds` is the new all-directive geometric
  bridge used to obtain these results.

The exact matrix hypotheses are in `CommonMatrix/Family.lean`. No recurrence,
balance, tiling, coincidence, measure bound, or spectral property is an extra
hypothesis of the final conjecture theorem. The proofs construct the needed
intermediate data from the raw matrix conditions.

The torus translation is `Price.Directive.vector p d.freq`, with coordinates
`-d.freq i` modulo one after omitting the pivot letter `p`. Its dimension is
the alphabet cardinality minus one. Its sign follows the chosen prefix
discrepancy convention.

## Source layout

| Files | Role |
|---|---|
| `CommonMatrix/Family.lean`, `Target.lean` | Raw hypotheses, actual symbolic target |
| `PowerIrreducibility.lean`, `PisotContraction.lean`, `UniformBalance.lean` | Algebraic powers, summable contraction, uniform balance |
| `Symbolic.lean`, `SymbolicOrigin.lean`, `PrefixCoding.lean` | Actual nonempty minimal shifts, aligned words, torus coding |
| `Compactness.lean`, `VolumeCompactness.lean`, `MassTransfer.lean` | Recurrent-point principle and upper semicontinuous mass transfer |
| `PrismGraph.lean`, `PrismVolume.lean`, `PrismComparison.lean`, `ActualPrisms.lean` | Actual compact geometric graph, volume inequality, and the two inclusions |
| `Complete.lean` | All-directive prism bounds, measurable isomorphisms, exact spectral theorem |
| `Price/` | Unmodified supplied PRICE source dependencies |
| `CommonMatrixAudit.lean`, `verification/` | Statements, axiom audit and verification evidence |

Read `PROOF_GUIDE_ZH.md` for the detailed mathematical argument and its
correspondence to the Lean declarations. `PROVENANCE.md` identifies the
supplied foundation and the source boundary.

## Reproduction

The project uses Lean **4.36.0** and Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (the `v4.36.0` tag).

On a machine with Elan, Git and network access:

```bash
lake update
lake exe cache get
lake build CommonMatrix
lake env lean -j1 -DwarningAsError=true CommonMatrixAudit.lean
```

For an independent rebuild of **all local dependencies** into an empty
directory, then an export of the actual final proof dependency cone:

```bash
lake env python3 scripts/rebuild_fresh.py .verification/fresh
lake env python3 scripts/export_and_check.py .verification/fresh
```

The first script rejects a nonempty output directory and refuses dependency
paths containing precompiled `Price` or `CommonMatrix` modules. All local
source modules in the final dependency cone are recompiled with
`-DwarningAsError=true`; source and compiled-module hashes are recorded.

The second script verifies these hashes, exports both final theorem roots,
and runs `lake check --paranoid --json --from-export=...`. The export checks
must be tied to the build receipt: acceptance of an arbitrary export alone
does not establish a claim about unrelated project sources.

On a host where the required sandbox is unavailable, the second script
accepts the explicit option `--no-sandbox`. This forwards
`--inadvisably-no-sandbox` and records the reduced isolation. The actual
verification mode and outcomes for this delivery are in `verification/`.

## Scope

The theorem concerns common incidence matrices under the stated primitive,
unimodular and irreducible Pisot conditions. It does not assert a result for
arbitrarily varying incidence matrices, non-unimodular systems or reducible
Pisot-type matrices. This project has not been submitted to PaperLib by this
delivery. Machine verification is distinct from external mathematical review.

Source license: Apache-2.0, as in the supplied PRICE archive.

## Integration into the existing PRICE repository

The checked standalone snapshot is integrated without changing any of the 90 original PRICE proof files or the 20 new CommonMatrix proof files. The standalone `Audit.lean` is now `CommonMatrixAudit.lean`; the original PRICE audit remains `Audit.lean`. The fresh rebuild script copies the new audit to the historical name in its isolated output directory. The original verification receipts retain their original paths and hashes; when checking `verification/source-sha256.json`, map only its `Audit.lean` entry to `CommonMatrixAudit.lean`. All other Lean source paths are unchanged. See the standalone ZIP attached to the release for the exact original layout. The combined repository adds a library target and a README index; its integration has not been independently rebuilt with Lake.
