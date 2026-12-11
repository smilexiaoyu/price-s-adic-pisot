import Price.Previous

/-! # The submodule of chains of sublinear variation -/
open Filter Topology Finset
noncomputable section
namespace Price.Inflation
variable {G E C : Type*} [AddCommGroup G] [AddCommGroup C]
  [Module (AddMonoidAlgebra ℝ G) C] (F : Inflation G E C)

theorem partial_mass (n : ℕ) (x : C) (S : Finset E) :
    ∑ e ∈ S, |F.val n x e| ≤ F.mass n x := by
  classical
  rw [← sum_filter_of_ne (s := S) (p := fun e => e ∈ F.supp n x) (by
    intro e _ hn
    by_contra h
    exact hn (by simp [F.off n x e h]))]
  exact sum_le_sum_of_subset_of_nonneg (fun e h => (mem_filter.mp h).2) (fun _ _ _ => abs_nonneg _)

theorem mass_poly (n : ℕ) (p : AddMonoidAlgebra ℝ G) (x : C) :
    F.mass n (p • x) ≤ (∑ u ∈ p.coeff.support, |p.coeff u|) * F.mass n x := by
  classical
  unfold mass
  simp only [F.act]
  apply (sum_le_sum fun e _ => abs_sum_le_sum_abs (fun u =>
    p.coeff u * F.val n x (F.shift n u e)) p.coeff.support).trans
  rw [sum_comm,Finset.sum_mul]
  apply sum_le_sum
  intro u _
  simp only [abs_mul,← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← sum_image (f := fun e => |F.val n x e|) (F.shift n u).injective.injOn]
  exact F.partial_mass n x _

def slow (hadd : ∀ n x y e, F.val n (x + y) e = F.val n x e + F.val n y e) :
    Submodule (AddMonoidAlgebra ℝ G) C where
  carrier := {x | Tendsto (fun n => F.mass n x) atTop (𝓝 0)}
  zero_mem' := by
    have hz (n : ℕ) (e : E) : F.val n 0 e = 0 := by
      have hh := hadd n 0 0 e
      rw [zero_add] at hh
      linarith
    simp [mass,hz]
  add_mem' := by
    intro x y hx hy
    change Tendsto (fun n => F.mass n x) atTop (𝓝 0) at hx
    change Tendsto (fun n => F.mass n y) atTop (𝓝 0) at hy
    have ht := hx.add hy
    rw [add_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    · exact fun n => sum_nonneg fun _ _ => abs_nonneg _
    · intro n
      change F.mass n (x+y) ≤ F.mass n x + F.mass n y
      apply le_trans _ (add_le_add (F.partial_mass n x (F.supp n (x+y)))
        (F.partial_mass n y (F.supp n (x+y))))
      rw [← sum_add_distrib]
      exact sum_le_sum fun e _ => by rw [hadd]; exact abs_add_le _ _
  smul_mem' := by
    intro p x hx
    change Tendsto (fun n => F.mass n x) atTop (𝓝 0) at hx
    have ht := hx.const_mul (∑ u ∈ p.coeff.support, |p.coeff u|)
    rw [mul_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => sum_nonneg fun _ _ => abs_nonneg _) (fun n => F.mass_poly n p x)

end Price.Inflation
