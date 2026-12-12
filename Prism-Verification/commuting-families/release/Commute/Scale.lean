import Commute.Rates

/-! First crossing of a physical threshold, with a bound for subsequent levels. -/
open CommonMatrix PaperLib.Pisot.Native Finset Filter
namespace Twin.Bank

variable {n : ℕ} [AlphabetSize n] {J : Type*} (F : Bank Letter J) [Fintype J]

theorem bracket :
    ∃ b : ℝ, 1 < b ∧ ∀ (w : F.Path) (x : ℝ), 1 ≤ x →
      ∃ l : ℕ, x < F.rate w 0 l ∧ ∀ p N : ℕ, p ≤ N → F.rate w 0 (l+p) ≤ x * b ^ (N+1) := by
  classical
  have hn : (univ : Finset J).Nonempty := ⟨F.first, mem_univ _⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun j => (F.mdl j).β) hn
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => (F.mdl j).β) hn
  refine ⟨_, (F.mdl j).hb, fun w x hx => ?_⟩
  have lower (m : ℕ) : (F.mdl i).β ^ m ≤ F.rate w 0 m := by
    induction m with
    | zero => rw [pow_zero,F.rate_zero]
    | succ m ih =>
      rw [pow_succ,F.rate_succ]
      exact mul_le_mul ih (hi _ (mem_univ _)) (F.mdl i).bpos.le (F.rate_pos _ _ _).le
  have upper (s m : ℕ) : F.rate w s m ≤ (F.mdl j).β ^ m := by
    induction m with
    | zero => rw [pow_zero,F.rate_zero]
    | succ m ih =>
      rw [pow_succ,F.rate_succ]
      exact mul_le_mul ih (hj _ (mem_univ _)) (F.mdl _).bpos.le (pow_nonneg (F.mdl j).bpos.le _)
  have h : ∃ m, x < F.rate w 0 m := by
    obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (F.mdl i).hb).eventually
      (eventually_gt_atTop x)).exists
    exact ⟨m,lt_of_lt_of_le hm (lower m)⟩
  refine ⟨Nat.find h,Nat.find_spec h,fun p N hp => ?_⟩
  have hpos : Nat.find h ≠ 0 := by
    intro hz
    have hs := Nat.find_spec h
    rw [hz,F.rate_zero] at hs
    exact hx.not_gt hs
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hu := Nat.find_min h (show l < Nat.find h by omega)
  rw [show Nat.find h + p = l + (p+1) by omega,F.rate_add]
  exact mul_le_mul (le_of_not_gt hu)
    (le_trans (upper _ _) (pow_le_pow_right₀ (F.mdl j).hb.le (Nat.succ_le_succ hp)))
    (F.rate_pos _ _ _).le (zero_le_one.trans hx)

end Twin.Bank
