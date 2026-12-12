import Commute.Rates
import Commute.Mixed

/-! The matrix of every nonempty ordered block is irreducible Pisot. -/
open CommonMatrix PaperLib.Pisot.Native Matrix
noncomputable section
namespace Twin.Bank

variable {n : ℕ} [AlphabetSize n] {J : Type*} (F : Bank Letter J)

theorem rate_pisot (w : F.Path) (s : ℕ) {m : ℕ} (hm : 0 < m) :
    IrreduciblePisot (F.T w s m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [F.T_succ]
    let j := (w (s+m)).idx
    by_cases h : 0 < m
    · have hf : F.f ≠ 0 := by
        obtain ⟨i⟩ := (F.ok F.first).alphabet
        intro e
        exact (freq_pos (F.mdl F.first) i).ne' (congrFun e i)
      exact PowersMix.product (ih h) (F.ok j).pisot (F.rate_gt w s h)
        (F.mdl j).hb F.f hf (F.rate_eig w s m)
        (shared_eig (F.mdl F.first) (F.mdl j) (F.comm F.first j))
    · have e : F.T w s m = 1 := by simp [T,show m = 0 by omega]
      rw [e,one_mul]
      exact (F.ok j).pisot

end Twin.Bank
