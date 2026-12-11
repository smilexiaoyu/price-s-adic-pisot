import Price.Drawing
import Price.Parents
import Price.Compare

/-! # A discrepancy between two finite marked windows is visible at level zero -/
open Matrix Filter Topology Set MeasureTheory Finset
open scoped symmDiff
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

def traceChain (D : Finset (Edge A)) : Chain A := ∑ d ∈ D, atom d.1 d.2

def Draws (σ : Seq A) (s : ℕ) (D : Finset (Edge A)) (e : Edge A) : Prop :=
  ∃ d ∈ D, Hits σ s d e

def Realizes (h : PRIC σ a b) (s : ℕ) (y : A → ℝ) (v : A → ℤ) (m : ℤ)
    (D : Finset (Edge A)) : Prop :=
  ∀ d, d ∈ D ↔ |layerZ d.1| ≤ m ∧ y ∈ markEvent h s (shiftEdge v d)

theorem LimitSystem.draw_value (L : LimitSystem h) (r : ℕ) (y : A → ℝ)
    (hy : y ∈ regularPhases h (L.cut r)) (v : A → ℤ) (m : ℤ)
    (D : Finset (Edge A)) (hd : Realizes h (L.cut r) y v m D) (e : Edge A)
    [Decidable (Draws σ (L.cut r) D e)] :
    L.inflation.val r (traceChain D) e = if Draws σ (L.cut r) D e
      then (total (mat σ 0 (L.cut r)))⁻¹ else 0 := by
  classical
  have expand (S : Finset (Edge A)) : L.inflation.val r (traceChain S) e =
      ∑ d ∈ S, L.inflation.val r (atom d.1 d.2) e := by
    induction S using Finset.induction_on with
    | empty =>
      have he := L.inflation_add r 0 0 e
      rw [add_zero] at he
      simp only [traceChain,sum_empty]
      linarith
    | @insert d S hds ih =>
      unfold traceChain at *
      rw [sum_insert hds,sum_insert hds,L.inflation_add,ih]
  rw [expand]
  split
  · rename_i he
    obtain ⟨d,hD,hh⟩ := he
    rw [sum_eq_single_of_mem d hD]
    · unfold Hits at hh
      rw [L.inflation_atom,ite_eq_left hh]
    · intro c hC hne
      rw [L.inflation_atom]
      apply ite_eq_right
      intro hc
      exact hne (h.unique_draw _ hy v e c d ((hd _).mp hC).2 hc ((hd _).mp hD).2 hh)
  · rename_i he
    apply sum_eq_zero
    intro d hD
    rw [L.inflation_atom]
    exact ite_eq_right fun hh => he ⟨d,hD,hh⟩

def Agree (m W : ℤ) (D E : Finset (Edge A)) : Prop :=
  ∀ d : Edge A, m - W < |layerZ d.1| → (d ∈ D ↔ d ∈ E)

def Nearby (σ : Seq A) (s : ℕ) (h : PRIC σ a b) (y : A → ℝ) (u v : A → ℤ) (W : ℤ) : Prop :=
  ∀ (e d c : Edge A), y ∈ markEvent h s (shiftEdge u d) →
    y ∈ markEvent h s (shiftEdge v c) → Hits σ s d e → Hits σ s c e →
      |layerZ d.1 - layerZ c.1| ≤ W

theorem visible {s : ℕ} {y : A → ℝ} {u v : A → ℤ} {m W : ℤ} {D E : Finset (Edge A)}
    (hd : Realizes h s y u m D) (he : Realizes h s y v m E)
    (ha : Agree m W D E) (hn : Nearby σ s h y u v W) (e : Edge A)
    (hd' : Draws σ s D e) (he' : ¬ Draws σ s E e) :
    probePoint h s e.1 y ∈ shiftedBand h s u e.2 ∧
      probePoint h s e.1 y ∉ shiftedBand h s v e.2 := by
  obtain ⟨d,hD,hx⟩ := hd'
  have hdm := ((hd d).mp hD).2
  refine ⟨(h.draw_shift ..).mpr ⟨d,hdm,hx⟩,?_⟩
  intro hv
  obtain ⟨c,hcm,hx'⟩ := (h.draw_shift ..).mp hv
  have hcc := hn e d c hdm hcm hx hx'
  have hsmall : |layerZ d.1| ≤ m-W :=
    le_of_not_gt fun hl => he' ⟨d,(ha d hl).mp hD,hx⟩
  have hbound := (abs_le.mp hcc)
  have hh := abs_le.mp hsmall
  exact he' ⟨c,(he c).mpr ⟨abs_le.mpr (by constructor <;> omega),hcm⟩,hx'⟩

theorem LimitSystem.match_error (L : LimitSystem h) (r : ℕ) (y : A → ℝ)
    (hy : y ∈ regularPhases h (L.cut r)) {u v : A → ℤ} {m W : ℤ} {D E : Finset (Edge A)}
    (hd : Realizes h (L.cut r) y u m D) (he : Realizes h (L.cut r) y v m E)
    (ha : Agree m W D E) (hn : Nearby σ (L.cut r) h y u v W) (e : Edge A)
    (hne : L.inflation.val r (traceChain D - traceChain E) e ≠ 0) :
    |L.inflation.val r (traceChain D - traceChain E) e| ≤ (total (mat σ 0 (L.cut r)))⁻¹ ∧
      probePoint h (L.cut r) e.1 y ∈ baseError h (L.cut r) u v e.2 := by
  classical
  have hp := (inv_pos.mpr (h.total_pos (L.cut r))).le
  rw [L.inflation_sub,L.draw_value r y hy _ _ D hd,L.draw_value r y hy _ _ E he] at hne ⊢
  by_cases h1 : Draws σ (L.cut r) D e <;> by_cases h2 : Draws σ (L.cut r) E e <;>
    simp only [h1,h2,↓reduceIte,sub_self,sub_zero,zero_sub,ne_eq,not_true_eq_false] at hne ⊢
  · exact ⟨(abs_of_nonneg hp).le,Or.inl (visible hd he ha hn e h1 h2)⟩
  · have hn' : Nearby σ (L.cut r) h y v u W := by
      intro x c d hc hd hx hx'
      rw [abs_sub_comm]
      exact hn x d c hd hc hx' hx
    exact ⟨by rw [abs_neg,abs_of_nonneg hp],
      Or.inr (visible he hd (fun d h => (ha d h).symm) hn' e h2 h1)⟩

end Price.Directive
