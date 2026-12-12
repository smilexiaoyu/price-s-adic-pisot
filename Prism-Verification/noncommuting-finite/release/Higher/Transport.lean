import Higher.Basic
import Higher.Compound

open Matrix Finset Price.Directive
noncomputable section
namespace Sadic

variable {n : ℕ}

def tight (M : Mat n) (q : ℝ) := ∀ j, (c2norm M : ℝ) ≤ q * ∑ i, (M i j : ℝ)

def wedgeNorm (x y : Vec n) : ℝ := ∑ p : Pair n, |wedge x y p|

theorem wedgeNorm_nonneg (x y : Vec n) : 0 ≤ wedgeNorm x y := sum_nonneg fun _ _ => abs_nonneg _

private theorem row_wedge_le (x y : Vec n) (i : Fin n) :
    (∑ j, |x i*y j-x j*y i|) ≤ wedgeNorm x y := by
  let F (a b : Fin n) : ℝ := if a=i then |x a*y b-x b*y a| else 0
  have hs : (∑ j, |x i*y j-x j*y i|) =
      ∑ p : Pair n, (F p.val.1 p.val.2 + F p.val.2 p.val.1) := by
    have h := sum_pairs F (by intro a; simp [F])
    simpa [F] using h
  rw [hs]
  apply sum_le_sum
  intro p _
  have hab : p.val.1 ≠ p.val.2 := ne_of_lt p.property
  by_cases ha : p.val.1=i
  · have hb : p.val.2 ≠ i := by intro hb; exact hab (ha.trans hb.symm)
    simp only [F,ite_eq_left ha,ite_eq_right hb,add_zero,wedge]
    exact le_refl _
  · by_cases hb : p.val.2=i
    · simp only [F,ite_eq_right ha,ite_eq_left hb,zero_add,wedge]
      exact (abs_sub_comm ..).le
    · simp only [F,ite_eq_right ha,ite_eq_right hb,add_zero,wedge]
      exact abs_nonneg _

theorem wedgeNorm_le_sum (x : Vec n) {g : Vec n} (hg : normed g) :
    wedgeNorm x g ≤ ∑ i, |x i| := by
  let F (a b : Fin n) : ℝ := if a=b then 0 else |x a| *g b
  have hs : (∑ a, ∑ b, F a b) =
      ∑ p : Pair n, (F p.val.1 p.val.2 + F p.val.2 p.val.1) :=
    sum_pairs F (by intro a; simp [F])
  calc
    wedgeNorm x g ≤ ∑ p : Pair n, (F p.val.1 p.val.2 + F p.val.2 p.val.1) := by
      apply sum_le_sum
      intro p _
      have hab : p.val.1 ≠ p.val.2 := ne_of_lt p.property
      simp only [F,ite_eq_right hab,ite_eq_right hab.symm,wedge]
      exact (abs_sub ..).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg (hg.1 _),abs_of_nonneg (hg.1 _)])
    _ = ∑ a, ∑ b, F a b := hs.symm
    _ ≤ ∑ a, ∑ b, |x a| *g b := by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      unfold F
      split
      · exact mul_nonneg (abs_nonneg _) (hg.1 _)
      · exact le_refl _
    _ = ∑ a, |x a| := by simp only [← mul_sum,hg.2,mul_one]

theorem projection_le_wedge {f : Vec n} (hf : normed f) (z : Fin n → ℤ) (i : Fin n) :
    |piVec f z i| ≤ wedgeNorm (fun a => (z a : ℝ)) f := by
  have he : piVec f z i = ∑ j, ((z i:ℝ)*f j-(z j:ℝ)*f i) := by
    rw [sum_sub_distrib,← mul_sum,← sum_mul,hf.2,mul_one]
    rfl
  rw [he]
  exact (abs_sum_le_sum_abs ..).trans (row_wedge_le _ _ i)

theorem cast_mulVec (M : Mat n) (z : Fin n → ℤ) :
    (fun i => ((M *ᵥ z) i : ℝ)) = M.map (Int.castRingHom ℝ) *ᵥ (fun i => (z i : ℝ)) := by
  ext i
  simp [mulVec,dotProduct]

theorem wedge_decay_one {M : Mat n} {q : ℝ} {f g : Vec n}
    (ht : tight M q) (hf : normed f) (hg : normed g) (he : between M f g)
    (z : Fin n → ℤ) :
    wedgeNorm (fun i => ((M *ᵥ z) i : ℝ)) f ≤ q * wedgeNorm (fun i => (z i : ℝ)) g := by
  obtain ⟨r,hr,he⟩ := he
  have hr' : (∑ j, (∑ i, (M i j : ℝ))*g j) = r := by
    have h := congrArg (fun v : Vec n => ∑ i, v i) he
    simp only [mulVec,dotProduct,map_apply,Int.coe_castRingHom,Pi.smul_apply,smul_eq_mul,
      ← mul_sum,hf.2,mul_one] at h
    rw [sum_comm] at h
    simpa only [sum_mul] using h
  have hu : (c2norm M : ℝ) ≤ q*r := by
    calc
      (c2norm M:ℝ) = ∑ j, (c2norm M:ℝ)*g j := by rw [← mul_sum,hg.2,mul_one]
      _ ≤ ∑ j, (q*(∑ i, (M i j:ℝ)))*g j :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ht j) (hg.1 j)
      _ = q*r := by simp only [mul_assoc,← mul_sum,hr']
  have hw : wedgeNorm (M.map (Int.castRingHom ℝ) *ᵥ (fun i => (z i:ℝ)))
      (M.map (Int.castRingHom ℝ) *ᵥ g) = r * wedgeNorm (fun i => ((M *ᵥ z) i:ℝ)) f := by
    rw [← cast_mulVec,he]
    unfold wedgeNorm
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    unfold wedge
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [show ((M *ᵥ z) p.val.1 : ℝ)*(r*f p.val.2)-((M *ᵥ z) p.val.2 : ℝ)*(r*f p.val.1) =
      r*(((M *ᵥ z) p.val.1 : ℝ)*f p.val.2-((M *ᵥ z) p.val.2 : ℝ)*f p.val.1) by ring,
      abs_mul,abs_of_pos hr]
  have h := real_wedge_bound M (fun i => (z i : ℝ)) g
  change wedgeNorm _ _ ≤ (c2norm M:ℝ) * wedgeNorm _ _ at h
  rw [hw] at h
  apply (mul_le_mul_iff_right₀ hr).mp
  convert h.trans (mul_le_mul_of_nonneg_right hu (wedgeNorm_nonneg _ _)) using 1; ring

theorem wedge_decay {σ : Seq n} {q : ℝ} (hq : 0 ≤ q)
    (ht : ∀ k, tight (incidence (σ k)) q) {s m : ℕ}
    (f : ℕ → Vec n) (hn : ∀ t, normed (f t))
    (he : ∀ t, between (incidence (σ t)) (f t) (f (t+1))) (z : Fin n → ℤ) :
    wedgeNorm (fun i => ((mat σ s m *ᵥ z) i : ℝ)) (f s) ≤
      q^m * wedgeNorm (fun i => (z i : ℝ)) (f (s+m)) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    have hb : mat σ (s+m) 1 = incidence (σ (s+m)) := by
      have h : block σ (s+m) 1 = σ (s+m) := by funext a; simp [block]
      unfold mat
      rw [h]
    rw [mat_append,hb,← mulVec_mulVec,pow_succ,mul_assoc,Nat.add_succ]
    exact (ih _).trans (mul_le_mul_of_nonneg_left
      (wedge_decay_one (ht _) (hn _) (hn _) (he _) z) (pow_nonneg hq m))

theorem decay_raw {σ : Seq n} {q : ℝ} (hq : 0 ≤ q)
    (ht : ∀ k, tight (incidence (σ k)) q) {s m : ℕ}
    (f : ℕ → Vec n) (hn : ∀ t, normed (f t))
    (he : ∀ t, between (incidence (σ t)) (f t) (f (t+1))) (z : Fin n → ℤ) (i : Fin n) :
    |piVec (f s) (mat σ s m *ᵥ z) i| ≤ q^m * ∑ j, |(z j:ℝ)| :=
  (projection_le_wedge (hn s) _ i).trans ((wedge_decay hq ht f hn he z).trans
    (mul_le_mul_of_nonneg_left (wedgeNorm_le_sum _ (hn (s+m))) (pow_nonneg hq m)))

end Sadic
