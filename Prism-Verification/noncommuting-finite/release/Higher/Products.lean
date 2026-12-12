import Higher.Grouping
import Higher.Compound
import Powers.Alphabet

/-! Ordered matrix products and the exact matrix family of a grouped directive. -/
open Matrix Price.Directive
noncomputable section
namespace Sadic

variable {A B J : Type*} [Fintype A] [DecidableEq A]

/-- The order is the actual order of the substitution layers, from left to right. -/
def orderedProduct (F : J → Matrix A A ℤ) : (L : ℕ) → (Fin L → J) → Matrix A A ℤ
  | 0,_ => 1
  | L+1,w => orderedProduct F L (fun i => w i.castSucc) * F (w (Fin.last L))

theorem orderedProduct_nz (F : J → Matrix A A ℤ) (hnz : ∀ j, (F j).det ≠ 0)
    (L : ℕ) (w : Fin L → J) : (orderedProduct F L w).det ≠ 0 := by
  induction L with
  | zero => simp [orderedProduct]
  | succ L ih =>
    rw [orderedProduct,det_mul]
    exact mul_ne_zero (ih _) (hnz _)

omit [Fintype A] in
theorem mat_single (σ : Price.Directive.Seq A) (s : ℕ) :
    mat σ s 1 = incidence (σ s) := by
  simp [mat,block]

theorem mat_eq_ordered (σ : Price.Directive.Seq A) (F : J → Matrix A A ℤ)
    (s L : ℕ) (w : Fin L → J)
    (he : ∀ i : Fin L, incidence (σ (s+i.val)) = F (w i)) :
    mat σ s L = orderedProduct F L w := by
  induction L with
  | zero => simp [orderedProduct]
  | succ L ih =>
    rw [mat_append,mat_single,orderedProduct]
    have hl := he (Fin.last L)
    simp only [Fin.val_last] at hl
    rw [hl]
    rw [ih (fun i => w i.castSucc) (fun i => he i.castSucc)]

theorem group_matrix_choice (σ : Price.Directive.Seq A) (F : J → Matrix A A ℤ)
    (he : ∀ k, ∃ j, incidence (σ k) = F j) (L s : ℕ) :
    ∃ w : Fin L → J, incidence (group σ L s) = orderedProduct F L w := by
  choose b hb using he
  refine ⟨fun i => b (s*L+i.val),?_⟩
  exact mat_eq_ordered σ F (s*L) L _ (fun i => hb _)

variable [Fintype B] [DecidableEq B]

theorem orderedProduct_reindex (e : A ≃ B) (F : J → Matrix A A ℤ)
    (L : ℕ) (w : Fin L → J) :
    orderedProduct (fun j => reindex e e (F j)) L w = reindex e e (orderedProduct F L w) := by
  induction L with
  | zero => simp [orderedProduct]
  | succ L ih =>
    simp only [orderedProduct,ih]
    exact (map_mul (Matrix.reindexRingEquiv ℤ e) _ _).symm

omit [DecidableEq A] [DecidableEq B] in
theorem column_reindex (e : A ≃ B) (M : Matrix A A ℤ) (j : B) :
    (∑ i, reindex e e M i j) = ∑ i, M i (e.symm j) := by
  exact Equiv.sum_comp e.symm (fun i => M i (e.symm j))

end Sadic
