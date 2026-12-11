import Price.Frequency
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Integral independence of frequencies at each directive level -/

open Matrix Filter Finset Polynomial
namespace Price.Directive
variable {A : Type*} [DecidableEq A] [Fintype A] {σ : Seq A} {n l : ℕ → ℕ}

/-- A row annihilating the frequencies has bounded integral images at every later cut. -/
private theorem bounded_rows (h : PRIC σ n l) (s : ℕ) (q : A → ℤ)
    (hz : ∑ i, (q i : ℝ) * h.freq s i = 0) :
    ∃ B : ℤ, ∀ m j, |(q ᵥ* mat σ s m) j| ≤ B := by
  obtain ⟨D, hD⟩ := h.freq_spec s
  obtain ⟨B, hB⟩ := exists_nat_gt (∑ i, |(q i : ℝ)| * D)
  refine ⟨B, fun m j => ?_⟩
  let w := block σ s m j
  have hw : w ∈ language σ s := ⟨m, j, List.infix_refl _⟩
  have he : ((q ᵥ* mat σ s m) j : ℝ) =
      ∑ i, (q i : ℝ) * (num i w - (w.length : ℝ) * h.freq s i) := by
    simp only [vecMul, dotProduct, Int.cast_sum, Int.cast_mul, mul_sub, sum_sub_distrib]
    have hs : ∑ i, (q i : ℝ) * (w.length * h.freq s i) = 0 := by
      calc
        _ = (w.length : ℝ) * (∑ i, (q i : ℝ) * h.freq s i) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => mul_left_comm _ _ _
        _ = 0 := by rw [hz, mul_zero]
    rw [hs, sub_zero]
    rfl
  have hb : |((q ᵥ* mat σ s m) j : ℝ)| ≤ B := by
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => ?_).trans hB.le)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD w hw i) (abs_nonneg _)
  exact_mod_cast hb

/-- A rational matrix with irreducible characteristic polynomial of degree at least two
has no nonzero fixed row. -/
private theorem fixed_row_zero (M : Matrix A A ℚ) (v : A → ℚ)
    (hirr : Irreducible M.charpoly) (hd : 2 ≤ Fintype.card A) (hv : v ᵥ* M = v) :
    v = 0 := by
  by_contra hne
  have root : M.charpoly.IsRoot 1 := by
    change M.charpoly.eval 1 = 0
    rw [Matrix.eval_charpoly, map_one]
    by_contra hn
    have hz : v ᵥ* (1 - M) = 0 := by rw [vecMul_sub, vecMul_one, hv, sub_self]
    apply hne
    calc
      v = v ᵥ* ((1-M) * (1-M)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), vecMul_one]
      _ = 0 := by rw [← vecMul_vecMul, hz, zero_vecMul]
  have he := eq_of_monic_of_associated (monic_X_sub_C (1 : ℚ)) M.charpoly_monic
    ((irreducible_X_sub_C 1).associated_of_dvd hirr (dvd_iff_isRoot.mpr root))
  have hdeg := congrArg Polynomial.natDegree he
  rw [natDegree_X_sub_C, Matrix.charpoly_natDegree_eq_dim] at hdeg
  omega

theorem PRIC.independent (h : PRIC σ n l) (s : ℕ) (q : A → ℤ)
    (hz : ∑ i, (q i : ℝ) * h.freq s i = 0) : q = 0 := by
  obtain ⟨B, hB⟩ := bounded_rows h s q hz
  let row (m : ℕ) := q ᵥ* mat σ s m
  let box := Set.univ.pi (fun _ : A => Set.Icc (-B) B)
  have hbox : box.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  have hm (m : ℕ) : row m ∈ box := fun j _ => abs_le.mp (hB m j)
  obtain ⟨v, _, hrec⟩ := (frequently_exists_finite (l := atTop) hbox
    (p := fun v m => row m = v)).mp
    (Frequently.of_forall fun m => ⟨row m, hm m, rfl⟩)
  obtain ⟨a, ha⟩ := hrec.exists
  obtain ⟨k, hk⟩ := eventually_atTop.mp (h.irreducible (s+a))
  obtain ⟨b, hb, he⟩ := frequently_atTop.mp hrec (a+k)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ b by omega)
  have hfix : v ᵥ* mat σ (s+a) r = v := by
    simpa only [← ha, row, mat_append σ s a r, vecMul_vecMul] using he
  let M := (mat σ (s+a) r).map (Int.castRingHom ℚ)
  have hrat : (fun i => (v i : ℚ)) ᵥ* M = fun i => (v i : ℚ) := by
    funext j
    simpa only [M, vecMul, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
      Int.coe_castRingHom] using congrArg (Int.cast : ℤ → ℚ) (congrFun hfix j)
  have hzero := fixed_row_zero M _ (hk r (by omega)) h.letters hrat
  have hv : v = 0 := by
    funext j
    exact_mod_cast (show (v j : ℚ) = 0 from congrFun hzero j)
  calc
    q = q ᵥ* (mat σ s a * (mat σ s a)⁻¹) := by
      rw [Matrix.mul_nonsing_inv _ (h.unit_det s a), vecMul_one]
    _ = 0 := by rw [← vecMul_vecMul, ← show row a = q ᵥ* mat σ s a from rfl, ha, hv, zero_vecMul]

end Price.Directive
