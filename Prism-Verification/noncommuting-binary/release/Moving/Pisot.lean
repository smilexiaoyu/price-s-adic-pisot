import Moving.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! Binary positive matrices which contract the transverse coordinate absolutely.
No commutation hypothesis appears in the product estimates. -/
open CommonMatrix Matrix Polynomial Finset
noncomputable section
namespace Drift

structure Good (M : Mat) : Prop where
  pos : ∀ i j, 0 < M i j
  nz : M.det ≠ 0
  small : ∀ j, |M.det| < ∑ i, M i j

def minCol (M : Mat) : ℤ := min (M 0 0 + M 1 0) (M 0 1 + M 1 1)

theorem minCol_le (M : Mat) (j : Fin 2) : minCol M ≤ ∑ i, M i j := by
  rw [Fin.sum_univ_two]
  fin_cases j
  · exact min_le_left ..
  · exact min_le_right ..

namespace Good
variable {M N : Mat}

theorem small_min (h : Good M) : |M.det| < minCol M := by
  have h0 := h.small 0
  have h1 := h.small 1
  rw [Fin.sum_univ_two] at h0 h1
  exact lt_min h0 h1

theorem min_pos (h : Good M) : 0 < minCol M :=
  lt_of_le_of_lt (abs_nonneg _) h.small_min

theorem min_mul_col (h : Good M) (g : Good N) (j : Fin 2) :
    minCol M * minCol N ≤ ∑ i, (M*N) i j := by
  have h1 := mul_le_mul_of_nonneg_right (minCol_le M 0) (g.pos 0 j).le
  have h2 := mul_le_mul_of_nonneg_right (minCol_le M 1) (g.pos 1 j).le
  have hM : 0 < minCol M := by
    exact h.min_pos
  have h3 := mul_le_mul_of_nonneg_left (minCol_le N j) hM.le
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at *
  linarith

theorem min_mul (h : Good M) (g : Good N) : minCol M * minCol N ≤ minCol (M*N) := by
  have h0 := h.min_mul_col g 0
  have h1 := h.min_mul_col g 1
  rw [Fin.sum_univ_two] at h0 h1
  exact le_min h0 h1

theorem mul (h : Good M) (g : Good N) : Good (M*N) := by
  refine ⟨?_,by rw [det_mul]; exact mul_ne_zero h.nz g.nz,fun j => ?_⟩
  · intro i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact add_pos (mul_pos (h.pos ..) (g.pos ..)) (mul_pos (h.pos ..) (g.pos ..))
  rw [det_mul,abs_mul]
  exact lt_of_lt_of_le (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h.small_min.le g.small_min
    (abs_nonneg _) h.min_pos) (h.min_mul_col g j)

theorem primitive (h : Good M) : Primitive M :=
  ⟨1,by decide,by rw [pow_one]; exact h.pos⟩

theorem roots (h : Good M) : ∃ x y : ℝ, (minCol M : ℝ) ≤ x ∧ 1 < x ∧
    x+y = M.trace ∧ x*y = M.det ∧ |y| < 1 ∧ 0 < |y| := by
  let a := (M 0 0 : ℝ)
  let b := (M 0 1 : ℝ)
  let c := (M 1 0 : ℝ)
  let d := (M 1 1 : ℝ)
  have hb : 0 < b := by unfold b; exact_mod_cast h.pos 0 1
  have hc : 0 < c := by unfold c; exact_mod_cast h.pos 1 0
  let r := Real.sqrt ((a-d)^2 + 4*b*c)
  let x := (a+d+r)/2
  let y := (a+d-r)/2
  have hr : r ^ 2 = (a-d)^2 + 4*b*c := Real.sq_sqrt (by positivity)
  have hr' : 0 ≤ r := Real.sqrt_nonneg _
  have he : x + y = M.trace := by
    rw [Matrix.trace,Fin.sum_univ_two]
    simp only [diag_apply,Int.cast_add]
    unfold x y a d
    ring
  have hd : x*y = M.det := by
    rw [det_fin_two]
    push_cast
    change _ = a*d - b*c
    unfold x y
    linear_combination -hr / 4
  have hx : a < x := by
    unfold x
    by_contra! h'
    have : r ≤ a-d := by linarith
    nlinarith [mul_pos hb hc]
  have hmin : (minCol M : ℝ) ≤ x := by
    by_contra! hl
    have ha : x < a+c := hl.trans_le (by
      unfold minCol a c
      push_cast
      exact min_le_left ..)
    have hd' : x < b+d := hl.trans_le (by
      unfold minCol b d
      push_cast
      exact min_le_right ..)
    have hcross : (a+c-x)*b+(b+d-x)*(x-a) = 0 := by
      unfold x
      linear_combination -hr / 4
    exact (add_pos (mul_pos (sub_pos.mpr ha) hb)
      (mul_pos (sub_pos.mpr hd') (sub_pos.mpr hx))).ne' hcross
  have hbig : 1 < x := lt_of_lt_of_le (by
    have h1 : (1 : ℤ) < minCol M := by
      have := abs_pos.mpr h.nz
      have := h.small_min
      omega
    exact_mod_cast h1) hmin
  have hsmall : |(M.det : ℝ)| < x := lt_of_lt_of_le (by exact_mod_cast h.small_min) hmin
  rw [← hd,abs_mul,abs_of_pos (zero_lt_one.trans hbig)] at hsmall
  refine ⟨x,y,hmin,hbig,he,hd,?_,?_⟩
  · exact (mul_lt_mul_iff_right₀ (zero_lt_one.trans hbig)).mp (by simpa using hsmall)
  · refine abs_pos.mpr fun hy => ?_
    rw [hy,mul_zero] at hd
    exact h.nz (by exact_mod_cast hd.symm)

private theorem integral_root (M : Mat) (q : ℚ)
    (hq : (M.map (Int.castRingHom ℚ)).charpoly.IsRoot q) : ∃ n : ℤ, (n:ℚ) = q := by
  have hi : IsIntegral ℤ q := by
    refine ⟨M.charpoly,Matrix.charpoly_monic M,?_⟩
    rw [Matrix.charpoly_map] at hq
    simpa [IsRoot,eval_map,aeval_def] using hq
  simpa using (IsIntegrallyClosed.isIntegral_iff.mp hi)

private theorem root_iff {K : Type*} [Field K] (M : Mat) (z : K) :
    (M.map (Int.castRingHom K)).charpoly.IsRoot z ↔
    z^2 - (M.trace:K)*z + M.det = 0 := by
  rw [Matrix.charpoly_map,Matrix.charpoly_fin_two]
  simp [IsRoot]

theorem pisot (h : Good M) : IrreduciblePisot M := by
  obtain ⟨x,y,_,hx,ht,hd,hy,hpos⟩ := h.roots
  refine ⟨?_,x,hx,?_,?_⟩
  · apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin]; decide
    intro q hq
    obtain ⟨m,rfl⟩ := integral_root M q hq
    have hz : (m:ℝ)^2 - (M.trace:ℝ)*m + M.det = 0 := by
      exact_mod_cast (root_iff M _).mp hq
    rw [← ht,← hd] at hz
    have hf : ((m:ℝ)-x)*((m:ℝ)-y) = 0 := by linear_combination hz
    have hg : ∃ n : ℤ, (n:ℝ) = y := by
      rcases mul_eq_zero.mp hf with he|he
      · exact ⟨M.trace - m,by push_cast; linarith⟩
      · exact ⟨m,sub_eq_zero.mp he⟩
    obtain ⟨n,hn⟩ := hg
    rw [← hn] at hy hpos
    have hn' : (0:ℤ) < |n| := by exact_mod_cast hpos
    have hn'' : |n| < (1:ℤ) := by exact_mod_cast hy
    omega
  · apply (root_iff M _).mpr
    have ht' : (x:ℂ) + y = M.trace := by exact_mod_cast ht
    have hd' := congrArg Complex.ofReal hd
    rw [Complex.ofReal_mul, Complex.ofReal_intCast] at hd'
    rw [← ht', ← hd']
    ring
  · intro z hz
    have ht' : (x:ℂ) + y = M.trace := by exact_mod_cast ht
    have hd' := congrArg Complex.ofReal hd
    rw [Complex.ofReal_mul, Complex.ofReal_intCast] at hd'
    rw [root_iff,← ht',← hd'] at hz
    have hf : (z-x)*(z-y) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hf with he|he
    · exact Or.inl (sub_eq_zero.mp he)
    · right
      rw [sub_eq_zero.mp he,Complex.norm_real,Real.norm_eq_abs]
      exact hy

end Good

def ratio (M : Mat) : ℝ := |(M.det:ℝ)| / (minCol M : ℝ)

theorem Good.ratio_lt_one {M : Mat} (h : Good M) : ratio M < 1 :=
  (div_lt_one (by exact_mod_cast h.min_pos : 0 < (minCol M:ℝ))).mpr
    (by exact_mod_cast h.small_min)

theorem Good.ratio_pos {M : Mat} (h : Good M) : 0 < ratio M :=
  div_pos (abs_pos.mpr (by exact_mod_cast h.nz)) (by exact_mod_cast h.min_pos)

theorem Good.tight_ratio {M : Mat} (h : Good M) : tight M (ratio M) := by
  intro j
  have hle : (minCol M : ℝ) ≤ ∑ i, (M i j : ℝ) := by exact_mod_cast minCol_le M j
  apply le_trans _ (mul_le_mul_of_nonneg_left hle h.ratio_pos.le)
  exact le_of_eq (div_mul_cancel₀ _ (by exact_mod_cast h.min_pos.ne' : (minCol M:ℝ) ≠ 0)).symm

private theorem prod_data (l : List Mat) (hn : l ≠ []) (h : ∀ M ∈ l, Good M) :
    Good l.prod ∧ (l.map minCol).prod ≤ minCol l.prod ∧
    0 < (l.map minCol).prod ∧ (l.map ratio).prod < 1 ∧
    (l.map ratio).prod * ((l.map minCol).prod : ℝ) = |(l.prod.det:ℝ)| := by
  induction l with
  | nil => contradiction
  | cons M l ih =>
    have hM := h M (List.mem_cons_self ..)
    have e : ratio M * (minCol M : ℝ) = |(M.det:ℝ)| :=
      div_mul_cancel₀ _ (by exact_mod_cast hM.min_pos.ne')
    by_cases hl : l = []
    · subst l
      simpa using And.intro hM (And.intro (le_refl (minCol M))
        (And.intro hM.min_pos (And.intro hM.ratio_lt_one e)))
    obtain ⟨g,hb,hc,hd,he⟩ := ih hl (fun X hx => h X (List.mem_cons_of_mem M hx))
    simp only [List.prod_cons,List.map_cons]
    refine ⟨hM.mul g, (mul_le_mul_of_nonneg_left hb hM.min_pos.le).trans (hM.min_mul g),
      mul_pos hM.min_pos hc, ?_, ?_⟩
    · exact lt_trans (mul_lt_of_lt_one_right hM.ratio_pos hd) hM.ratio_lt_one
    rw [Matrix.det_mul,Int.cast_mul,Int.cast_mul,abs_mul,← e,← he]
    ring

/-- Quantitative spectral bounds for an arbitrary nonempty ordered product. -/
theorem product_roots (l : List Mat) (hn : l ≠ []) (h : ∀ M ∈ l, Good M) :
    Good l.prod ∧ CommonMatrix.IrreduciblePisot l.prod ∧
    ∃ x y : ℝ, x+y = l.prod.trace ∧ x*y = l.prod.det ∧
      ((l.map minCol).prod : ℝ) ≤ x ∧ |y| ≤ (l.map ratio).prod ∧ (l.map ratio).prod < 1 := by
  obtain ⟨g,hb,hc,hd,he⟩ := prod_data l hn h
  obtain ⟨x,y,hx,hx1,ht,hdet,_,_⟩ := g.roots
  have hlo : ((l.map minCol).prod : ℝ) ≤ x :=
    (show ((l.map minCol).prod : ℝ) ≤ (minCol l.prod:ℝ) by exact_mod_cast hb).trans hx
  refine ⟨g,g.pisot,x,y,ht,hdet,hlo,?_,hd⟩
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < (l.map minCol).prod by exact_mod_cast hc)).mp
  rw [he,← hdet,abs_mul,abs_of_pos (zero_lt_one.trans hx1),mul_comm x]
  exact mul_le_mul_of_nonneg_left hlo (abs_nonneg _)

end Drift
