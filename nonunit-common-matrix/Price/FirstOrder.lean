import Price.Frame

/-! # Laurent evaluation on the diagonal and the determinant of a family of chains -/

open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A]

def pairingZ (b : (A → ℤ) → ℝ) : Laurent A →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ b).comp (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

omit [Fintype A] [DecidableEq A] in
theorem pairing_single (b : (A → ℤ) → ℝ) (z : A → ℤ) (r : ℝ) :
    pairingZ b (AddMonoidAlgebra.single z r) = r * b z := by
  change Finsupp.linearCombination ℝ b (AddMonoidAlgebra.single z r).coeff = _
  simp [AddMonoidAlgebra.coeff_single]

omit [Fintype A] in
theorem pairing_shift (b : (A → ℤ) → ℝ) (p : Laurent A) (i : A) :
    pairingZ b (p * (monomialZ (counts [i]) - 1)) =
      pairingZ (fun z => b (z + counts [i]) - b z) p := by
  induction p using AddMonoidAlgebra.induction_on with
  | of z =>
    change pairingZ b (monomialZ z * _) = pairingZ _ (monomialZ z)
    simp only [mul_sub, mul_one, map_sub, monomialZ, AddMonoidAlgebra.single_mul_single,
      pairing_single, one_mul]
  | add x y hx hy => rw [add_mul,map_add,map_add,hx,hy]
  | smul r x hx => rw [smul_mul_assoc,map_smul,map_smul,hx]

theorem test_closed {C : Chain A} (hc : boundaryZ C = 0) (b : (A → ℤ) → ℝ) :
    ∑ i, pairingZ (fun z => b (z + counts [i]) - b z) (C i) = 0 := by
  simp_rw [← pairing_shift, ← map_sum]
  change pairingZ b (boundaryZ C) = 0
  rw [hc,map_zero]

omit [Fintype A] [DecidableEq A] in
theorem pairing_add (p : Laurent A) (b d : (A → ℤ) → ℝ) :
    pairingZ (fun z => b z + d z) p = pairingZ b p + pairingZ d p := by
  change (∑ z ∈ p.coeff.support, p.coeff z * (b z + d z)) =
    (∑ z ∈ p.coeff.support, p.coeff z * b z) + ∑ z ∈ p.coeff.support, p.coeff z * d z
  simp only [mul_add,sum_add_distrib]

def diagHeight (z : A → ℤ) : ℝ := ∑ a, (z a : ℝ)

theorem diagHeight_step (z : A → ℤ) (i : A) : diagHeight (z + counts [i]) = diagHeight z + 1 := by
  simp only [diagHeight,Pi.add_apply,Int.cast_add,sum_add_distrib,← Int.cast_sum,sum_counts]
  simp

def diagonalCharacter (t : ℝ) : Multiplicative (A → ℤ) →* ℝ where
  toFun z := Real.exp (t * diagHeight z.toAdd)
  map_one' := by simp [diagHeight]
  map_mul' := by
    intro x y
    change Real.exp (t * diagHeight (x.toAdd + y.toAdd)) = _
    simp only [diagHeight,Pi.add_apply,Int.cast_add,
      sum_add_distrib,mul_add,Real.exp_add]

def specialize (t : ℝ) : Laurent A →+* ℝ :=
  (AddMonoidAlgebra.lift ℝ ℝ (A → ℤ) (diagonalCharacter t)).toRingHom

omit [DecidableEq A] in
theorem specialize_apply (p : Laurent A) (t : ℝ) :
    specialize t p = ∑ z ∈ p.coeff.support, p.coeff z * Real.exp (t * diagHeight z) := by
  exact AddMonoidAlgebra.lift_apply (diagonalCharacter t) p

omit [DecidableEq A] in
theorem specialize_zero (p : Laurent A) :
    specialize 0 p = pairingZ (fun _ => 1) p := by
  rw [specialize_apply]
  simp only [zero_mul,Real.exp_zero]
  rfl

omit [DecidableEq A] in
theorem specialize_derivative (p : Laurent A) :
    HasDerivAt (fun t => specialize t p) (pairingZ diagHeight p) 0 := by
  simp_rw [specialize_apply]
  change HasDerivAt _ (∑ z ∈ p.coeff.support, p.coeff z * diagHeight z) _
  apply HasDerivAt.fun_sum (A := fun z t => p.coeff z * Real.exp (t * diagHeight z))
  intro z _
  simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (diagHeight z)).exp.const_mul (p.coeff z))

theorem closed_constant {C : Chain A} (hc : boundaryZ C = 0) (i : A) :
    pairingZ (fun _ => 1) (C i) = 0 := by
  have ht := test_closed hc (fun z => (z i : ℝ))
  rw [sum_eq_single i] at ht
  · simpa [counts] using ht
  · intro j _ hj
    have hz (z : A → ℤ) : ((z + counts [j]) i : ℝ) - (z i : ℝ) = 0 := by
      simp [counts,hj]
    simp_rw [hz]
    change ∑ z ∈ (C j).coeff.support, (C j).coeff z * 0 = 0
    simp
  · simp

theorem closed_first {C : Chain A} (hc : boundaryZ C = 0) (i : A) :
    pairingZ diagHeight (C i) = -∑ j, pairingZ (fun z => (z i : ℝ)) (C j) := by
  have ht := test_closed hc (fun z => diagHeight z * (z i : ℝ))
  have hx (j : A) : pairingZ (fun z => diagHeight (z + counts [j]) *
      ((z + counts [j]) i : ℝ) - diagHeight z * (z i : ℝ)) (C j) =
      pairingZ (fun z => (z i : ℝ)) (C j) + if j = i then pairingZ diagHeight (C i) else 0 := by
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl]
      have he (z : A → ℤ) : diagHeight (z + counts [i]) * ((z + counts [i]) i : ℝ) -
          diagHeight z * (z i : ℝ) = (z i : ℝ) + (diagHeight z + 1) := by
        rw [diagHeight_step]
        simp [counts]
        ring
      simp_rw [he]
      rw [pairing_add,pairing_add,closed_constant hc,add_zero]
    · rw [ite_eq_right hj,add_zero]
      have he (z : A → ℤ) : diagHeight (z + counts [j]) * ((z + counts [j]) i : ℝ) -
          diagHeight z * (z i : ℝ) = (z i : ℝ) := by
        rw [diagHeight_step]
        simp [counts,hj]
        ring
      simp_rw [he]
  simp_rw [hx,sum_add_distrib] at ht
  simpa using eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ht)

theorem closed_sum {C : Chain A} (hc : boundaryZ C = 0) :
    ∑ j, pairingZ diagHeight (C j) = 0 := by
  have hx := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun i _ => closed_first hc i)
  rw [sum_neg_distrib,sum_comm (f := fun i j => pairingZ (fun z => (z i : ℝ)) (C j))] at hx
  have he (j : A) : ∑ i, pairingZ (fun z => (z i : ℝ)) (C j) = pairingZ diagHeight (C j) := by
    change (∑ i, ∑ z ∈ (C j).coeff.support, (C j).coeff z * (z i : ℝ)) =
      (∑ z ∈ (C j).coeff.support, (C j).coeff z * diagHeight z)
    rw [sum_comm]
    simp only [diagHeight,mul_sum]
  simp_rw [he] at hx
  linarith

def transverseMoment (f : A → ℝ) (C : Chain A) (i : A) : ℝ :=
  ∑ j, pairingZ (fun z => piVec f z i) (C j)

theorem closed_transverse {C : Chain A} (hc : boundaryZ C = 0) (f : A → ℝ) (i : A) :
    pairingZ diagHeight (C i) = -transverseMoment f C i := by
  have he (j : A) : pairingZ (fun z => piVec f z i) (C j) =
      pairingZ (fun z => (z i : ℝ)) (C j) - pairingZ diagHeight (C j) * f i := by
    change (∑ z ∈ (C j).coeff.support, (C j).coeff z * ((z i : ℝ) - diagHeight z * f i)) =
      (∑ z ∈ (C j).coeff.support, (C j).coeff z * (z i : ℝ)) -
      (∑ z ∈ (C j).coeff.support, (C j).coeff z * diagHeight z) * f i
    simp only [mul_sub, sum_sub_distrib, sum_mul, mul_assoc]
  simp only [transverseMoment,he,sum_sub_distrib,← sum_mul,closed_sum hc,zero_mul,sub_zero]
  exact closed_first hc i

theorem closed_scaled {C : Chain A} (hc : boundaryZ C = 0) (f : A → ℝ) (i : A) :
    Tendsto (fun n : ℕ => specialize (1 / (n + 1 : ℝ)) (C i) * (1 / (n + 1 : ℝ))⁻¹)
      atTop (𝓝 (-transverseMoment f C i)) := by
  have ht : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 1 / (n + 1 : ℝ) ≠ 0 by positivity⟩
  have hd := (specialize_derivative (C i)).tendsto_slope_zero.comp ht
  rw [← closed_transverse hc]
  apply hd.congr
  intro n
  simp only [Function.comp_apply,zero_add,specialize_zero,closed_constant hc,sub_zero,smul_eq_mul]
  ring

end Price.Directive
