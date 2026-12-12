import Moving.Basic

/-! Projected count errors contract in absolute size, in moving coordinates. -/
open Matrix Price.Directive
noncomputable section
namespace Drift

private theorem wedge {f : Vec} (hf : normed f) (z : Fin 2 → ℤ) (i : Fin 2) :
    |piVec f z i| = |(z 0 : ℝ) * f 1 - (z 1 : ℝ) * f 0| := by
  have h := hf.2
  rw [Fin.sum_univ_two] at h
  fin_cases i
  · apply congrArg abs
    change piVec f z 0 = _
    simp only [piVec, Fin.sum_univ_two]
    linear_combination -(z 0 : ℝ) * h
  · rw [← abs_neg ((z 0 : ℝ) * f 1 - (z 1 : ℝ) * f 0)]
    apply congrArg abs
    change piVec f z 1 = _
    simp only [piVec, Fin.sum_univ_two]
    linear_combination -(z 1 : ℝ) * h

theorem decay_one {M : Mat} {q : ℝ} {f g : Vec} (ht : tight M q)
    (hf : normed f) (hg : normed g) (he : between M f g)
    (z : Fin 2 → ℤ) (i : Fin 2) :
    |piVec f (M *ᵥ z) i| ≤ q * |piVec g z i| := by
  obtain ⟨r,hr,he⟩ := he
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  simp only [mulVec,dotProduct,Fin.sum_univ_two,map_apply,Int.coe_castRingHom,
    Pi.smul_apply,smul_eq_mul] at e0 e1
  have hu : |(M.det : ℝ)| ≤ q*r := by
    have hf' := hf.2
    have hg' := hg.2
    have h0 := mul_le_mul_of_nonneg_right (ht 0) (hg.1 0)
    have h1 := mul_le_mul_of_nonneg_right (ht 1) (hg.1 1)
    simp only [Fin.sum_univ_two] at hf' hg' h0 h1
    calc
      _ = |(M.det : ℝ)| * g 0 + |(M.det : ℝ)| * g 1 := by rw [← mul_add,hg',mul_one]
      _ ≤ _ := add_le_add h0 h1
      _ = q * r := by linear_combination q * e0 + q * e1 + q * r * hf'
  have hw :
      r * (((M *ᵥ z) 0 : ℝ) * f 1 - ((M *ᵥ z) 1 : ℝ) * f 0) =
      (M.det : ℝ) * ((z 0 : ℝ) * g 1 - (z 1 : ℝ) * g 0) := by
    rw [mul_sub, mul_left_comm r _ (f 1), mul_left_comm r _ (f 0), ← e1, ← e0]
    simp only [mulVec,dotProduct,Fin.sum_univ_two,det_fin_two,Int.cast_add,
      Int.cast_mul,Int.cast_sub]
    ring
  rw [wedge hf,wedge hg]
  apply (mul_le_mul_iff_right₀ hr).mp
  rw [← abs_of_pos hr, ← abs_mul,hw,abs_mul,abs_of_pos hr,← mul_assoc,mul_comm r q]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

/-- The product order is the order of the actual directive. -/
theorem decay {σ : Seq} {q : ℝ} (hq : 0 ≤ q) (ht : ∀ k, tight (incidence (σ k)) q)
    {s m : ℕ} (f : ℕ → Vec) (hn : ∀ t, normed (f t))
    (he : ∀ t, between (incidence (σ t)) (f t) (f (t+1))) (z : Fin 2 → ℤ) (i : Fin 2) :
    |piVec (f s) (mat σ s m *ᵥ z) i| ≤ q^m * |piVec (f (s+m)) z i| := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have hb : mat σ (s+m) 1 = incidence (σ (s+m)) := by
      have h : block σ (s+m) 1 = σ (s+m) := by funext a; simp [block]
      unfold mat
      rw [h]
    rw [mat_append,hb,← mulVec_mulVec,pow_succ,mul_assoc,Nat.add_succ]
    exact (ih _).trans (mul_le_mul_of_nonneg_left
      (decay_one (ht _) (hn _) (hn _) (he _) z i) (pow_nonneg hq m))

end Drift
