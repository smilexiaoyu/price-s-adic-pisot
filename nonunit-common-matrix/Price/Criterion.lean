import Price.Windows
import Price.Small

/-! # An endpoint record criterion for all finite alphabets -/
open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

def WindowCriterion (L : LimitSystem h) : Prop :=
  ∃ (K : ℕ) (ε : ℝ), 0 < ε ∧ ∀ v : A → ℤ, ‖piVec L.f v‖ < ε → Windows L v K

theorem LimitSystem.full_of_windows (L : LimitSystem h) (hw : WindowCriterion L) :
    FullMoments L := by
  obtain ⟨K,ε,he,hs⟩ := hw
  obtain ⟨q⟩ := h.alphabet
  obtain ⟨v,hv,hd⟩ := small_projected_basis L.f L.generic q he
  exact L.full_of_approx q v hd (fun j => (hs _ (hv j)).approximates)

theorem LimitSystem.degree_of_windows (L : LimitSystem h) (hw : WindowCriterion L) :
    h.degree = 1 :=
  L.degree_of_full (L.full_of_windows hw)

variable [MeasurableSpace A] [BorelSpace A]

theorem reduction_to_windows (hs : ∀ (τ : Seq A) (n l : ℕ → ℕ) (H : PRIC τ n l),
    RecurrentLeft τ n → ∃ L : LimitSystem H, WindowCriterion L) : PRICEConjecture A := by
  apply reduction_to_moments
  intro τ n l H hE
  obtain ⟨L,hL⟩ := hs τ n l H hE
  exact ⟨L,L.full_of_windows hL⟩

end Price.Directive
