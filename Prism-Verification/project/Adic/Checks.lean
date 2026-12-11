import Adic.Theorem
import Nonunit.Example
open Price.Directive CommonMatrix MeasureTheory

namespace Prism

/-- Non-vacuity test on two different substitutions, with no
restriction on their ordering. -/
theorem determinant_two (w : ℕ → Bool) :
    let F := Nonunit.Example.family
    F.matrix.det = 2 ∧
    Geometric (by decide : 2 ≤ 2) (F.directive w) F.matrix (fun k => F.incidence_eq (w k)) := by
  exact ⟨Nonunit.Example.determinant,all_directives _ _ _ _
    Nonunit.Example.primitive Nonunit.Example.pisot⟩

/-- An expanding one-letter substitution has a singleton symbolic space.
Even the first nonzero circle coordinate of the proposed full rotation
precludes an almost-everywhere equivariant map from such a space. -/
theorem singleton_obstruction {X : Type*} [Subsingleton X] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X) (β : ℝ) (hβ : 1 < β)
    (f : X → UnitAddCircle) :
    ¬ (∀ᵐ x ∂μ, f (T x) = f x + ((β⁻¹ : ℝ) : UnitAddCircle)) := by
  intro h
  obtain ⟨x,hx⟩ := h.exists
  rw [Subsingleton.elim (T x) x] at hx
  have hz : ((β⁻¹ : ℝ) : UnitAddCircle) = 0 := add_left_cancel (hx.symm.trans (add_zero _).symm)
  obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp hz
  rw [zsmul_eq_mul,mul_one] at hz
  have h1 : (0:ℝ) < z := hz.symm ▸ inv_pos.mpr (zero_lt_one.trans hβ)
  have h2 : (z:ℝ) < 1 := hz.symm ▸ inv_lt_one_of_one_lt₀ hβ
  have ha : 0 < z := by exact_mod_cast h1
  have hb : z < 1 := by exact_mod_cast h2
  omega

theorem unary_obstruction (σ : Price.Directive.Seq (Fin 1))
    (μ : Measure (space σ 0)) [IsProbabilityMeasure μ] (β : ℝ) (hβ : 1 < β)
    (f : space σ 0 → UnitAddCircle) :
    ¬ (∀ᵐ x ∂μ, f (shift σ 0 x) = f x + ((β⁻¹ : ℝ) : UnitAddCircle)) :=
  singleton_obstruction μ (shift σ 0) β hβ f
end Prism
