import Price.Tiles
import Price.CodeCore
import Price.Spectrum

/-! # A concrete torus coding for the two-sided S-adic subshift -/
open Filter Topology Set Function MeasureTheory
noncomputable section
namespace Price.Directive
variable {A : Type*} {σ : Seq A} {s : ℕ} {n l : ℕ → ℕ}

/-- Delete coordinate p on the zero-sum plane and reduce the others modulo one.
With this identification the transverse integer lattice has covolume one. -/
abbrev Coord (p : A) := {a : A // a ≠ p}

def quotient (p : A) : (A → ℝ) →+ UnitAddTorus (Coord p) where
  toFun x i := (x i.val : UnitAddCircle)
  map_zero' := by funext i; exact AddCircle.coe_zero _
  map_add' x y := by funext i; exact AddCircle.coe_add _ _ _

theorem continuous_quotient (p : A) : Continuous (quotient p) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i.val)

def vector (p : A) (f : A → ℝ) : UnitAddTorus (Coord p) := fun i => ((-f i.val : ℝ) : UnitAddCircle)

variable [DecidableEq A]

theorem quotient_one (p : A) (f : A → ℝ) (x : space σ s) :
    quotient p (disp f x 1) = vector p f := by
  funext i
  change ((num i.val (window x.val 0 1) - ((window x.val 0 1).length : ℝ) * f i.val : ℝ)
    : UnitAddCircle) = ((-f i.val : ℝ) : UnitAddCircle)
  have h0 : (num i.val (window x.val 0 1) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨counts (window x.val 0 1) i.val, by simp [num]⟩
  rw [length_window, Nat.cast_one, one_mul, AddCircle.coe_sub, h0, zero_sub, AddCircle.coe_neg]

variable [Fintype A] [TopologicalSpace A] [DiscreteTopology A]

def PRIC.phase (h : PRIC σ n l) (x : space σ s) (p : A) :
    space σ s → UnitAddTorus (Coord p) := quotient p ∘ (h.prefixModel x).lift

theorem PRIC.continuous_phase (h : PRIC σ n l) (x : space σ s) (p : A) :
    Continuous (h.phase x p) :=
  (continuous_quotient p).comp (h.prefixModel x).continuous_lift

theorem PRIC.phase_step (h : PRIC σ n l) (x : space σ s) (p : A) (y : space σ s) :
    h.phase x p (translate 1 y) = h.phase x p y + vector p (h.freq s) := by
  let D := h.prefixModel x
  change quotient p (D.lift (D.shift y)) = quotient p (D.lift y) + _
  rw [D.lift_shift, map_add]
  exact congrArg (_ + ·) (quotient_one p (h.freq s) y)

theorem PRIC.phase_orbit (h : PRIC σ n l) (x : space σ s) (p : A) (y : space σ s)
    (i : ℤ) :
    ((Homeomorph.addRight (vector p (h.freq s))) ^ i) (h.phase x p y) =
      h.phase x p (translate i y) := by
  let R := Homeomorph.addRight (vector p (h.freq s))
  have step (v : space σ s) : h.phase x p (translate 1 v) = R (h.phase x p v) :=
    h.phase_step x p v
  change (R ^ i) (h.phase x p y) = _
  induction i using Int.induction_on generalizing y with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, Homeomorph.mul_apply, ← step, ih, translate_add]
  | pred i ih =>
    have rev : R⁻¹ (h.phase x p y) = h.phase x p (translate (-1) y) := by
      apply R.injective
      rw [← step, ← translate_add, add_neg_cancel, translate_zero]
      exact R.apply_symm_apply _
    rw [zpow_sub_one, Homeomorph.mul_apply, rev, ih, sub_eq_add_neg, translate_add]

def cell (p : A) (f : A → ℝ) (x : space σ s) (i : A) :=
  quotient p '' tile f x i

theorem PRIC.visit (h : PRIC σ n l) (x : space σ s) (p : A) (y : space σ s) (i : ℤ) :
    ((Homeomorph.addRight (vector p (h.freq s))) ^ i) (h.phase x p y) ∈
      cell p (h.freq s) x (y.val i) := by
  rw [h.phase_orbit]
  let D := h.prefixModel x
  refine ⟨D.lift (translate i y), ?_, rfl⟩
  have hm := D.lift_spec (translate i y) 0
  rw [D.empty_prefix, add_zero] at hm
  change _ ∈ tile (h.freq s) x (y.val (((0 : ℕ) : ℤ) + i)) at hm
  simpa only [Nat.cast_zero, zero_add] using hm

def PRIC.coding (h : PRIC σ n l) (x : space σ s) (p : A)
    (hd : DenseRange fun m : ℕ => m • vector p (h.freq s)) :
    PhaseCoding (space σ s) (UnitAddTorus (Coord p)) A ℤ where
  phase := h.phase x p
  continuous_phase := h.continuous_phase x p
  onto := (h.prefixModel x).phase_surjective (quotient p) (vector p (h.freq s))
    (continuous_quotient p) (quotient_one p (h.freq s)) hd
  shift := shift σ s
  continuous_shift := (shift σ s).continuous
  rotation := Homeomorph.addRight (vector p (h.freq s))
  intertwines := h.phase_step x p
  cell := cell p (h.freq s) x
  closed_cell i := ((h.compact_tile x i).image (continuous_quotient p)).isClosed
  word y := y.val
  separates := Subtype.val_injective
  time := id
  visits := h.visit x p

end Price.Directive
