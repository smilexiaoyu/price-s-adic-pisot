import CommonMatrix.Family
import CommonMatrix.Recurrence
import Price.Main

/-! # The recurrent part of the common-matrix problem

The two analytic/algebraic inputs below are deliberately explicit.  This file
does not assert that they have already been derived from `PisotFamily`.
It supplies the exact interface from those inputs to the existing PRICE proof.
-/

open Matrix Filter Topology
open Price Price.Directive

namespace CommonMatrix

variable {A I : Type*} [Fintype A] [DecidableEq A]

/-- A common positive power supplies P; ordinary prefix recurrence supplies R.
Algebraic irreducibility and uniform balance supply I and C directly. -/
theorem Family.recurrent_pric (F : Family A I) (w : ℕ → I)
    (hd : 2 ≤ Fintype.card A) (hp : Primitive F.matrix)
    (hu : IsUnit F.matrix.det)
    (hI : ∀ᶠ m in atTop,
      Irreducible (((F.matrix ^ m).map (Int.castRingHom ℚ)).charpoly))
    (hC : ∃ C, ∀ s, Balanced (language (F.directive w) s) C)
    (hw : PrefixRecurrent w) :
    ∃ n l : ℕ → ℕ, PRIC (F.directive w) n l := by
  obtain ⟨b, hb, hB⟩ := hp
  refine ⟨returnTimes hw b, fun k => k + b, ?_⟩
  refine {
    letters := hd
    nonerasing := fun s i => F.nonerasing hu (w s) i
    unimodular := ?_
    times := returnTimes_strictMono hw b
    lengths := ?_
    positive := ?_
    matchesAt := ?_
    irreducible := ?_
    balanced := ?_
  }
  · intro s
    simpa only [Family.directive, F.incidence_eq] using hu
  · intro a c hac
    exact Nat.add_lt_add_right hac b
  · exact ⟨b, hb, F.matrix ^ b, hB, fun k =>
      ⟨Nat.le_add_left b k, F.mat_eq_pow w (k + b - b) b⟩⟩
  · intro k j hj
    exact congrArg F.rule (returnTimes_match hw b k j hj)
  · intro s
    simpa only [F.mat_eq_pow] using hI
  · obtain ⟨C, hC⟩ := hC
    exact ⟨C, fun k => hC _⟩

variable [TopologicalSpace A] [DiscreteTopology A]
  [MeasurableSpace A] [BorelSpace A]

/-- The already-proved PRICE theorem yields both actual shift spectra at a
recurrent directive once the two displayed uniform inputs are available. -/
theorem Family.recurrent_spectrum_of_uniform_data (F : Family A I) (w : ℕ → I)
    (hd : 2 ≤ Fintype.card A) (hp : Primitive F.matrix)
    (hu : IsUnit F.matrix.det)
    (hI : ∀ᶠ m in atTop,
      Irreducible (((F.matrix ^ m).map (Int.castRingHom ℚ)).charpoly))
    (hC : ∃ C, ∀ s, Balanced (language (F.directive w) s) C)
    (hw : PrefixRecurrent w) :
    PureSystem (shift (F.directive w) 0) ∧ PureSystem (oneShift (F.directive w)) := by
  obtain ⟨n, l, H⟩ := F.recurrent_pric w hd hp hu hI hC hw
  obtain ⟨p⟩ := H.alphabet
  exact ⟨H.pure_discrete, (H.one_sided p).2⟩

end CommonMatrix
