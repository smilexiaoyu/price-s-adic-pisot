# Common-matrix S-adic Pisot shifts • Reviewer’s guide

Both manuscripts use the same letter and equation numbers. Pages 8–12 carry the comparison with the two classical geometric models. Page 13 records the scope of the claims. Page 14 reports the machine checks. The English text expands several arguments in §§1–5. The Chinese text includes a comparison table on page 13.

## Read the quantifiers first

Take any sequence of list substitutions on a fixed alphabet with at least two letters. The incidence matrix is the same at every step, by equality on every column. It is primitive and its characteristic polynomial is irreducible with one real root greater than one and all other roots strictly inside the unit disk. No assumption of recurrence, a Bernoulli law, recognizability, coincidence or a prior tiling enters the theorem. The arbitrary ordering is the ordering of letters in each substituted word at each level. It does not allow changing the counts, reversing composition order, or using different matrices.

Open [Prism.full](project/Adic/Full.lean) and [the Linux output of AuditFull](linux/logs/AuditFull.log). The witness includes equality with the input directive. Unfold the inherited assertions in the following order.

| Question | Lean source | What to check |
| --- | --- | --- |
| Does the realization remember measure and an inverse? | [Frame.TileExchange](project/Adic/Full.lean), [Measure](project/Adic/Measure.lean), [Volume](project/Adic/Volume.lean) | Verify both inverse laws, the measure on the fundamental region and the volume of each letter piece. |
| Do the coordinates use the primes actually dividing the determinant? | [Frame.Explicit](project/Adic/Coordinates.lean), [Kernel](project/Adic/Kernel.lean) | Check the raw product projection, all local kernels and the integer prefix formula. |
| Are the pieces actual prefix closures with a pointwise exchange law? | [Frame.Result](project/Adic/Theorem.lean) | Read `prefix_coordinates`, `exchange`, `rauzy`, `shape`, `covers` and `multiplicity_one`. The field `exchange` is pointwise. The decoded rearrangement in `TileExchange` agrees with the shift almost everywhere. |
| Is the map in each direction measurable on the right space? | [MeasuredRealization](project/Price/CodeCore.lean), [OneSide](project/Adic/OneSide.lean) | Inspect the invariant probability, its uniqueness, the conull restriction, the measurable equivalence, and the equality after taking the future. |
| Which stationary result is used? | [OverlapCoincidence](project/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/OverlapCoincidence.lean) | `PaperLib.Pisot.Native.exists_common_descendant_of_overlap` accepts an integral displacement and positive overlap. It has a proof in the included sources. |
| Why does switching need no recurrence? | [Uniform](project/Nonunit/Uniform.lean), [Returns](project/Nonunit/Returns.lean), [Placement](project/Nonunit/Placement.lean) | The finite table repeats. The proof uses powers of the intervening substitution only to witness hits. The gaps and the phase estimates apply to real blocks of the given sequence. |
| How do pairwise estimates exclude a large exceptional fibre? | [Offsets](project/Adic/Offsets.lean), [Sparse](project/Adic/Sparse.lean), [Coding](project/Adic/Coding.lean) | Check the uniform number of representatives before passing to a bound on the Haar measure of ambiguous phases. |
| Where is the separate spectral assertion? | [Nonunit.all_directives](project/Nonunit/Directive.lean) | It treats positive alphabet sizes, including the trivial one-letter shift. This declaration is compiled and lies outside the list of 19 individual axiom reports. |

## Three tests for the literature comparison

1. **Which factor?** [Arnoux–Mizutani–Sellami, §6.1](https://arxiv.org/pdf/1301.7316#page=14) ask about a designated continuous factor. Check the one-sided orbit closure, the projection along the frequency direction, the lattice, the base point, and the sign of the increment in (6). Equality on the dense prefix orbit and continuity identify the maps everywhere. The inverse is measurable on invariant conull sets. Their unimodular question already allows every directive. The non-unit parenthesis anticipates an additional local component.
2. **Which space?** [Minervino–Thuswaldner, §§3–4](https://www.numdam.org/item/10.5802/aif.2884.pdf) use the full representation space. The compact completion corresponds to the closure of the coefficient module in the finite factors. Check both equalities in (7). In particular the preimage in the localized module must be exactly the original module. Compare the stationary finite approximants in (4.12) and the subtiles in (8.2) with Lemma 3. No unit-volume convention for the full noncompact ambient space is needed.
3. **Which translations?** For each finite coset and each integer level, apply lattice multiplicity one, deleting a countable union of null sets. Equation (10) uses the pointwise inclusion from `Frame.Result.exchange`. The height increments are strictly positive and bounded away from zero. One crossing gives the left-closed, right-open window of (4.4) and (4.9). Then (11) gives the projected child transformation of (4.10) with every child label occurring once. For a constant directive this proves the statement of [Conjecture 9.3](https://www.numdam.org/item/10.5802/aif.2884.pdf#page=36). Under switching it relates two successive tilings with the same translation set. The worked endpoint on page 12 tests both orders.

These comparisons are mathematical arguments in the manuscripts. The Lean evidence checks the underlying prefix realization and mixed lattice tiling. For the stationary stepped tiling, see Nakaishi, Theorem 6, listed on page 15.

## Concrete limits

The main comparison makes no assertion for variable incidence matrices. It gives no boundary dimension, automatic finiteness property (F), global topological inverse, or switched suspension-flow theorem. At one letter the symbolic realization fails as specified. The one-letter geometric tiling has its own elementary proof.

