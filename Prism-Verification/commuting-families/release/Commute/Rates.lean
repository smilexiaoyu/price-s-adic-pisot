import Commute.Products
import Commute.Perron

/-! Ordered real substitution levels and their expansion factors. -/
open CommonMatrix PaperLib.Pisot.Native Matrix
noncomputable section
namespace Twin.Bank

variable {n : ℕ} [AlphabetSize n] {J : Type*} (F : Bank Letter J)

def mdl (j : J) : Nonunit.Model (F.core j) := (F.ok j).model.some

abbrev f := (F.mdl F.first).f

def rate (w : F.Path) (s : ℕ) : ℕ → ℝ
  | 0 => 1
  | m+1 => rate w s m * (F.mdl (w (s+m)).idx).β

theorem rate_zero (w : F.Path) (s : ℕ) : F.rate w s 0 = 1 := rfl

theorem rate_succ (w : F.Path) (s m : ℕ) :
    F.rate w s (m+1) = F.rate w s m * (F.mdl (w (s+m)).idx).β := rfl

theorem rate_pos (w : F.Path) (s m : ℕ) : 0 < F.rate w s m := by
  induction m with
  | zero => exact one_pos
  | succ m ih => exact mul_pos ih (F.mdl _).bpos

theorem rate_mono (w : F.Path) (s : ℕ) : StrictMono (F.rate w s) :=
  strictMono_nat_of_lt_succ fun m => by
    rw [F.rate_succ]
    exact lt_mul_of_one_lt_right (F.rate_pos w s m) (F.mdl _).hb

theorem rate_gt (w : F.Path) (s : ℕ) {m : ℕ} (hm : 0 < m) : 1 < F.rate w s m :=
  F.rate_mono w s hm

theorem rate_add (w : F.Path) (s l p : ℕ) :
    F.rate w s (l+p) = F.rate w s l * F.rate w (s+l) p := by
  induction p with
  | zero => rw [Nat.add_zero,F.rate_zero,mul_one]
  | succ p ih =>
    rw [← Nat.add_assoc l p 1,F.rate_succ,F.rate_succ w (s+l),ih,mul_assoc,Nat.add_assoc s]

theorem T_succ (w : F.Path) (s m : ℕ) :
    F.T w s (m+1) = F.T w s m * F.M (w (s+m)).idx := by
  have he : Price.Directive.block (F.directive w) (s+m) 1 = (w (s+m)).rule := by
    funext i
    simp [Price.Directive.block,directive]
  unfold T
  rw [Price.Directive.mat_append]
  congr 1
  unfold Price.Directive.mat
  rw [he,(w (s+m)).eqn]

theorem rate_eig (w : F.Path) (s m : ℕ) :
    (F.T w s m).map (Int.castRingHom ℝ) *ᵥ F.f = F.rate w s m • F.f := by
  induction m with
  | zero => simp [T,rate_zero]
  | succ m ih =>
    let j := (w (s+m)).idx
    have h : (F.M j).map (Int.castRingHom ℝ) *ᵥ F.f = (F.mdl j).β • F.f :=
      shared_eig (F.mdl F.first) (F.mdl j) (F.comm F.first j)
    have e := map_mul (Int.castRingHom ℝ).mapMatrix (F.T w s m) (F.M j)
    simp only [RingHom.mapMatrix_apply] at e
    rw [F.T_succ,e,← mulVec_mulVec,h,mulVec_smul,ih,smul_smul,mul_comm _ (F.rate w s m),
      F.rate_succ]

theorem rate_scale (w : F.Path) (s m : ℕ) (z : Population) :
    (F.mdl F.first).H (F.T w s m *ᵥ z) = F.rate w s m * (F.mdl F.first).H z := by
  induction m generalizing z with
  | zero => simp [T,rate_zero]
  | succ m ih =>
    let j := (w (s+m)).idx
    rw [F.T_succ,← mulVec_mulVec,ih,
      shared_push (F.mdl F.first) (F.mdl j) (F.comm F.first j),F.rate_succ,mul_assoc]

end Twin.Bank
