import Price.FixedLoss
import Price.Separate

/-! # Positive phase sets detecting every surviving edge force decay -/
open Matrix Filter Topology Set MeasureTheory Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

def Detected (L : LimitSystem h) (C : Chain A) (u v : A → ℤ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ β : ℝ, 0 < β ∧ ∀ᶠ r in atTop, ∃ E : Set (A → ℝ),
    IsCompact E ∧ β ≤ volume.real E ∧ (∀ x ∈ E, ∀ y ∈ E, ‖x-y‖ < δ) ∧
    ∀ e ∈ L.inflation.supp r C, L.inflation.val r C e ≠ 0 →
      |L.inflation.val r C e| ≤ (total (mat σ 0 (L.cut r)))⁻¹ ∧
      ∀ x ∈ E, probePoint h (L.cut r) e.1 x ∈ baseError h (L.cut r) u v e.2

theorem Detected.slow {L : LimitSystem h} {C : Chain A} {u v : A → ℤ}
    (ht : Detected L C u v) : SlowChain L C := by
  obtain ⟨D,hD⟩ := L.inflation.bounded C
  obtain ⟨δ,hδ,he⟩ := L.separate D
  obtain ⟨β,hβ,hE⟩ := ht δ hδ
  have hh := (tendsto_finsetSum univ fun i _ =>
    (error_vanishes h u v i).comp L.increasing.tendsto_atTop).div_const β
  simp only [Function.comp_apply,sum_const_zero,zero_div] at hh
  apply squeeze_zero' (Eventually.of_forall fun n =>
    show 0 ≤ L.inflation.mass n C from sum_nonneg fun _ _ => abs_nonneg _) _ hh
  filter_upwards [hE,he] with r hr hsep
  obtain ⟨E,hc,hb,hd,hbad⟩ := hr
  rw [le_div_iff₀ hβ]
  apply le_trans (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ L.inflation.mass r C from sum_nonneg fun _ _ => abs_nonneg _))
  refine L.probe_bound r C u v E hc ?_ hbad
  intro e he d hd' x hx y hy heq
  exact hsep e.1 d.1 (hD r e he) (hD r d hd') x y (hd x hx y hy) heq

end Price.Directive
