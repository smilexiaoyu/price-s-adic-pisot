import Price.Transverse

open Filter Topology Finset Set Matrix
noncomputable section
namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem sum_except {R : Type*} [AddCommMonoid R] (q : A) (g : A → R) :
    (∑ i : {a : A // a ≠ q}, g i.val) + g q = ∑ i, g i := by
  rw [← sum_subtype (univ.erase q) (p := fun a => a ≠ q) (fun a => by simp)]
  exact sum_erase_add _ _ (mem_univ q)

private theorem small_rotation (f : A → ℝ) (hf : GenericFreq f) (q : A) :
    DenseRange (fun t : ℕ => t • (fun i : {a : A // a ≠ q} =>
      ((-f i.val : ℝ) : UnitAddCircle))) := by
  apply denseRange_nsmul_of_no_integer_relation
  intro k m hm
  let a (i : A) : ℤ := if hi : i ≠ q then k ⟨i, hi⟩ else 0
  have ha : ∑ i, (a i : ℝ) * (-f i) = m := by
    rw [← sum_except q]
    have hval (i : {a : A // a ≠ q}) : a i.val = k i := by simp [a, i.property]
    simpa only [hval, show a q = 0 by simp [a], Int.cast_zero, zero_mul, add_zero] using hm
  have hz : (fun i => a i + m) = 0 := by
    apply hf.2.2
    simp only [Int.cast_add, add_mul, sum_add_distrib, ← mul_sum, hf.2.1, mul_one]
    simp only [mul_neg, sum_neg_distrib] at ha
    linarith
  have hm0 : m = 0 := by simpa [a] using congrFun hz q
  funext i
  simpa [a, i.property, hm0] using congrFun hz i.val

/-- Omitting one coordinate identifies the projected lattice with a dense subgroup. -/
private theorem small_dense (f : A → ℝ) (hf : GenericFreq f) (q : A) :
    DenseRange (fun (z : A → ℤ) (i : {a : A // a ≠ q}) => piVec f z i.val) := by
  let I := {a : A // a ≠ q}
  let Q : (I → ℝ) → (I → UnitAddCircle) := fun y i => (y i : UnitAddCircle)
  have ho : IsOpenMap Q := by
    apply IsOpenMap.piMap (f := fun (_ : I) (r : ℝ) => (r : UnitAddCircle))
    · exact fun _ => QuotientAddGroup.isOpenMap_coe
    · exact Eventually.of_forall fun _ => QuotientAddGroup.mk_surjective
  intro x
  apply mem_closure_iff.mpr
  intro U hU hx
  obtain ⟨n, y, hy, hny⟩ := (small_rotation f hf q).exists_mem_open (ho U hU)
    ⟨Q x, x, hx, rfl⟩
  have hk (i : I) : ∃ k : ℤ, (k : ℝ) = y i - n • (-f i.val) := by
    have hc : ((y i - n • (-f i.val) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, AddCircle.coe_nsmul, sub_eq_zero]
      exact congrFun hny i
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hc
  choose k hk using hk
  let z (i : A) : ℤ := if h : i ≠ q then k ⟨i,h⟩ else n - ∑ j, k j
  have hsum : ∑ a, z a = (n : ℤ) := by
    rw [← sum_except q]
    have hval (i : I) : z i.val = k i := by simp [z, i.property]
    simp [hval, show z q = (n : ℤ) - ∑ j, k j by simp [z]]
    rw [add_comm]
    exact sub_add_cancel (n : ℤ) (∑ j : I, k j)
  have hres : (fun i : I => piVec f z i.val) = y := by
    funext i
    simp only [piVec, ← Int.cast_sum, hsum, Int.cast_natCast, z, dite_eq_left i.property,
      hk, nsmul_eq_mul, mul_neg]
    ring
  exact ⟨y, hy, z, hres⟩

/-- Restore the omitted coordinate so that the coordinates sum to zero. -/
private def smallLift (q : A) (x : {a : A // a ≠ q} → ℝ) (i : A) : ℝ :=
  if h : i ≠ q then x ⟨i,h⟩ else -∑ k, x k

private theorem continuous_smallLift (q : A) : Continuous (smallLift q) := by
  apply continuous_pi
  intro i
  by_cases hi : i ≠ q
  · simpa only [smallLift, dite_eq_left hi] using
      (continuous_apply (⟨i, hi⟩ : {a : A // a ≠ q}) (A := fun _ => ℝ))
  · simp only [smallLift, dite_eq_right hi]
    fun_prop

private theorem smallLift_piVec (f : A → ℝ) (hf : GenericFreq f) (q : A) (z : A → ℤ) :
    smallLift q (fun i => piVec f z i.val) = piVec f z := by
  have hs : ∑ i, piVec f z i = 0 := by
    simp [piVec, sum_sub_distrib, ← mul_sum, hf.2.1]
  funext i
  by_cases hi : i ≠ q
  · simp [smallLift, hi]
  · obtain rfl := not_ne_iff.mp hi
    simp only [smallLift, ne_self_iff_false, dite_false]
    linarith [sum_except i (piVec f z)]

/-- With a unit column at q, diagonal entries on the remaining rows suffice. -/
private theorem small_model_det (q : A) (M : Matrix A A ℝ) (c : ℝ) (hc : c ≠ 0)
    (hq : M q q = 1) (hr : ∀ i, i ≠ q → ∀ j, M i j = if i = j then c else 0) :
    M.det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (M.isUnit_iff_isUnit_det).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  have hrow (i : A) (hi : i ≠ q) (u : A → ℝ) : (M *ᵥ u) i = c * u i := by
    simp [Matrix.mulVec, dotProduct, hr i hi, ite_mul]
  have heq (i : A) (hi : i ≠ q) : x i = y i := by
    have ha := congrFun h i
    rw [hrow i hi, hrow i hi] at ha
    exact mul_left_cancel₀ hc ha
  funext i
  by_cases hi : i ≠ q
  · exact heq i hi
  · have hiq : i = q := not_ne_iff.mp hi
    subst i
    have ha := congrFun h q
    change (∑ j, M q j * x j) = ∑ j, M q j * y j at ha
    rw [← sum_except q (fun j => M q j * x j), ← sum_except q (fun j => M q j * y j),
      hq, one_mul, one_mul] at ha
    have he (j : {a : A // a ≠ q}) : x j.val = y j.val := heq j.val j.property
    simpa only [he, add_right_inj] using ha

theorem small_projected_basis {A : Type*} [Fintype A] [DecidableEq A] (f : A → ℝ) (hf : GenericFreq f) (q : A) {ε : ℝ} (he : 0 < ε) :
    ∃ v : A → (A → ℤ), (∀ j, ‖piVec f (v j)‖ < ε) ∧
      (Matrix.of fun i j => if j = q then (if i = q then (1 : ℝ) else 0) else piVec f (v j) i).det ≠ 0 := by
  let I := {a : A // a ≠ q}
  let target (c : ℝ) (j : A) (i : I) : ℝ := if i.val = j then c else 0
  have ht (j : A) : Continuous (fun c => target c j) := by
    apply continuous_pi
    intro i
    by_cases h : i.val = j <;> simp [target, h] <;> fun_prop
  have ht0 (j : A) : smallLift q (target 0 j) = 0 := by
    funext i
    simp [smallLift, target]
  have hsmall : ∀ᶠ c : ℝ in 𝓝 0, ∀ j, ‖smallLift q (target c j)‖ < ε := by
    apply eventually_all.mpr
    intro j
    apply ((continuous_smallLift q).comp (ht j)).norm.continuousAt.eventually_lt continuousAt_const
    simpa only [Function.comp_apply, ht0, norm_zero] using he
  obtain ⟨c,hc,hcn⟩ := hsmall.exists_gt
  let M (x : A → I → ℝ) : Matrix A A ℝ := Matrix.of fun i j =>
    if j = q then (if i = q then 1 else 0) else smallLift q (x j) i
  have hdet : (M (target c)).det ≠ 0 := by
    apply small_model_det q _ c hc.ne' (by simp [M])
    intro i hi j
    by_cases hj : j = q
    · simp [M, hj, hi]
    · simp [M, hj, hi, smallLift, target]
  have hM : Continuous M := by
    apply continuous_matrix
    intro i j
    by_cases hj : j = q
    · simp [M, hj, continuous_const]
    · simp only [M, of_apply, ite_eq_right hj]
      exact (continuous_apply (A := fun _ : A => ℝ) i).comp
        ((continuous_smallLift q).comp (continuous_apply (A := fun _ : A => I → ℝ) j))
  let U := {x : A → I → ℝ | (∀ j, ‖smallLift q (x j)‖ < ε) ∧ (M x).det ≠ 0}
  have hU : U ∈ 𝓝 (target c) := by
    apply Filter.Eventually.and _ (hM.matrix_det.continuousAt.eventually_ne hdet)
    apply eventually_all.mpr
    intro j
    exact ((continuous_smallLift q).comp (continuous_apply j)).norm.continuousAt.eventually_lt
      continuousAt_const (hcn j)
  obtain ⟨v, hv⟩ := (DenseRange.piMap (fun (_ : A) => small_dense f hf q)).mem_nhds hU
  change (∀ j, ‖smallLift q (fun i => piVec f (v j) i.val)‖ < ε) ∧ _ at hv
  refine ⟨v, ?_, ?_⟩
  · simpa only [smallLift_piVec f hf] using hv.1
  · simpa only [M, Pi.map_apply, smallLift_piVec f hf] using hv.2

end Price.Directive
