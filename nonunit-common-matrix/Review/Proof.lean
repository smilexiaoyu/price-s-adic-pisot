import Review.Statement
import Nonunit.Directive

/-! Verification against the separately stated Mathlib problem. -/
open MeasureTheory
namespace Review

theorem product_eq {d : ℕ} (σ : ℕ → Fin d → List (Fin d)) :
    product σ = Price.Directive.block σ 0 := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih =>
    funext i
    rw [product, Price.Directive.block, Nat.zero_add, ih]

theorem spectral {X : Type} [MeasurableSpace X] {T : X → X} (h : Price.PureSystem T) :
    Spectral T := by
  obtain ⟨μ,hμ,⟨_,hT,hd⟩,hu⟩ := h
  refine ⟨⟨μ,⟨hμ,hT⟩,fun η hη => hu η hη.1 hη.2⟩, ?_⟩
  intro η hη hp
  obtain rfl := hu η hη hp
  let U := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hp
  apply top_unique
  conv_lhs => rw [← hd]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro v ⟨c,hc⟩
  by_cases hv : v = 0
  · rw [hv]; exact zero_mem _
  change U v = c • v at hc
  have hn : ‖c‖ = 1 := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv)
    rw [← norm_smul, ← hc, U.norm_map, one_mul]
  exact Submodule.subset_span ⟨hv,c,hn,hc⟩

theorem verified : Claim := by
  intro d h σ M hM hP hI hβ
  have hmat : ∀ t, Price.Directive.incidence (σ t) = M := by
    intro t
    exact Matrix.ext (hM t)
  obtain ⟨a,b⟩ := Nonunit.all_directives h σ M hmat hP ⟨hI,hβ⟩
  rw [product_eq]
  exact ⟨spectral a,spectral b⟩

end Review
