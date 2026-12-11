# Real and p-adic geometry for common-matrix S-adic Pisot shifts

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. See [the mathematical guide in Chinese](Real-Adic-Guide-ZH.md) and [the verification record](verification/README.md).

## The statement

Start with theorem `Prism.full` in [Adic/Full.lean](Adic/Full.lean). Its measure-preserving tile exchange extends the explicit coordinate theorem `Prism.explicit_real_padic`. The inherited conclusions are in `Frame.Explicit` in [Adic/Coordinates.lean](Adic/Coordinates.lean) and `Frame.Result` in [Adic/Theorem.lean](Adic/Theorem.lean). The public inputs consist of an integer $d\ge2$, any sequence of substitutions on $d$ letters, its common incidence matrix $M$ (columns count letters), primitivity, and the irreducible Pisot condition on the characteristic polynomial. There is no recurrence, recognizability, coincidence, unimodularity or tiling hypothesis.

For $p\mid |\det M|$ put $B_p=\bigcap_{m\ge0}M^m\mathbb Z_p^d$. The internal group used for the **symbolic shift** is
$$
 E=\{v\in\mathbb R^d:\textstyle\sum_i v_i=0\}
 \times\prod_{p\mid|\det M|}\mathbb Z_p^d/B_p.
$$
The implementation works with an isomorphic compact inverse-limit model for the second factor. The quotient maps out of Mathlib's p-adic integers, their continuity, surjectivity, quotient topology and exact kernels are proved. The diagonal copy of the zero-sum integer lattice is the kernel of a continuous quotient onto the compact rotation. Every directive has a two-sided and a one-sided Haar realization on invariant conull sets. The Rauzy pieces are closures of the actual prefix coordinates. Their translates form a locally finite covering with disjoint interiors and multiplicity one almost everywhere. Each piece is compact, is the closure of its nonempty interior and has Haar-null boundary.

For one letter the symbolic shift is trivial. The theorem `Prism.unary_obstruction` rules out even an almost-everywhere map intertwining it with the first expanding circle digit. `Prism.determinant_two` tests the theorem on two distinct substitutions with determinant two, in any order. `Prism.Frame.infinite_component` proves that each listed prime contributes an infinite group. `Prism.TwoPrimes.all_orders` tests a mixed example of determinant six. This release treats discrete symbolic time. It does not assert a global topological conjugacy, a number-field representation theorem for tiling flows, or a varying-matrix result.

With the Haar volume of the whole fundamental region set to one, the volume of piece $i$ equals the letter frequency $f_i$. The drawing preserves this restricted Haar measure. The decoder gives an almost-everywhere inverse and the action on the region is an almost-everywhere piecewise translation. See `Frame.TileExchange` in `Adic/Full.lean`.

## Reproduction

To inspect the recorded evidence without Lean, run `python3 scripts/check_evidence.py` with Python 3.10 or later. To rebuild, install the pinned Lean toolchain and make Mathlib and its dependencies available to Lake. The following commands run from the project root.

```sh
python3 scripts/review.py --source-only
lake exe cache get
lake build Adic Adic.Full Adic.TwoPrimes
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true AuditFull.lean
lake env lean -DwarningAsError=true AuditExamples.lean
```

For a full export and replay on a machine with the external checkers installed, run `python3 scripts/review.py --paranoid`. The script uses the default Lake sandbox policy. The review script writes transient artifacts under `.lake/audit/`. The main theorem can also be imported directly.

```lean
import Adic.Full
#check Prism.full
#print Prism.Frame.TileExchange
#print axioms Prism.full
#check Prism.explicit_real_padic
#print Prism.Frame.Explicit
#print Prism.Frame.Result
#print axioms Prism.explicit_real_padic
```

The directory structure and provenance are described in [PROVENANCE.md](PROVENANCE.md). This standalone package has not been submitted upstream. The name of a vendored directory does not imply upstream inclusion.
