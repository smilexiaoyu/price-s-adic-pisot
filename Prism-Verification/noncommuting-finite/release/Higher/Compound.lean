import Moving.Main

open Matrix Finset
noncomputable section
namespace Sadic

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def minor2 {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (i j a b : Fin n) : R := M i a * M j b - M i b * M j a

def compound2 {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Pair n) (Pair n) R :=
  fun p q => minor2 M p.val.1 p.val.2 q.val.1 q.val.2

def wedge {R : Type*} [CommRing R] {n : ℕ} (x y : Fin n → R) (p : Pair n) : R :=
  x p.val.1 * y p.val.2 - x p.val.2 * y p.val.1

theorem sum_pairs {R : Type*} [AddCommGroup R] {n : ℕ}
    (F : Fin n → Fin n → R) (hd : ∀ i, F i i = 0) :
    (∑ i, ∑ j, F i j) = ∑ p : Pair n, (F p.val.1 p.val.2 + F p.val.2 p.val.1) := by
  have hs : (∑ i, ∑ j, F i j) =
      (∑ i, ∑ j, if i < j then F i j else 0) +
      (∑ i, ∑ j, if j < i then F i j else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rcases lt_trichotomy i j with h|h|h
    · simp [h,not_lt_of_gt h]
    · subst j; simp [hd]
    · simp [h,not_lt_of_gt h]
  rw [hs,sum_comm (f := fun i j => if j < i then F i j else 0)]
  rw [← sum_add_distrib]
  simp only [← sum_add_distrib,← ite_add_zero]
  have hh := (Finset.sum_subtype (F := inferInstance) (univ.filter (fun p : Fin n × Fin n => p.1 < p.2))
    (by simp : ∀ x : Fin n × Fin n, x ∈ univ.filter (fun p => p.1 < p.2) ↔ x.1 < x.2)
    (fun p : Fin n × Fin n => F p.1 p.2 + F p.2 p.1))
  rw [sum_filter,Fintype.sum_prod_type] at hh
  exact hh

/-- Cauchy--Binet in degree two, written directly in coordinates. -/
theorem wedge_mul {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (x y : Fin n → R) :
    wedge (M *ᵥ x) (M *ᵥ y) = compound2 M *ᵥ wedge x y := by
  funext p
  unfold wedge compound2 minor2 mulVec dotProduct
  simp only [sum_mul,mul_sum,← sum_sub_distrib]
  rw [sum_pairs (F := fun a b => M p.val.1 b * x b * (M p.val.2 a * y a) -
    M p.val.2 b * x b * (M p.val.1 a * y a)) (by intro a; ring)]
  apply sum_congr rfl
  intro q _
  ring

/-- Maximum absolute column sum of the degree-two compound matrix, with value
zero when there are no index pairs. -/
def c2norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : ℤ :=
  ((univ.sup fun q : Pair n => ∑ p : Pair n, (compound2 M p q).natAbs : ℕ) : ℤ)

theorem c2norm_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : 0 ≤ c2norm M :=
  Int.natCast_nonneg _

theorem c2col_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (q : Pair n) :
    ∑ p : Pair n, |compound2 M p q| ≤ c2norm M := by
  have h := Finset.le_sup (f := fun q : Pair n => ∑ p : Pair n, (compound2 M p q).natAbs)
    (mem_univ q)
  change _ ≤ ((univ.sup fun q : Pair n => ∑ p : Pair n, (compound2 M p q).natAbs : ℕ) : ℤ)
  have hh : (∑ p : Pair n, ((compound2 M p q).natAbs : ℤ)) ≤
      ((univ.sup fun q : Pair n => ∑ p : Pair n, (compound2 M p q).natAbs : ℕ) : ℤ) := by exact_mod_cast h
  simpa only [Int.natCast_natAbs] using hh

theorem compound2_mul {R : Type*} [CommRing R] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) R) :
    compound2 (M*N) = compound2 M * compound2 N := by
  ext p q
  simpa only [wedge,compound2,minor2,Matrix.mul_apply,mulVec,dotProduct,mul_comm] using
    congrFun (wedge_mul M (fun j => N j q.val.1) (fun j => N j q.val.2)) p

theorem compound2_map_int {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℤ) :
    compound2 (M.map (Int.castRingHom R)) = (compound2 M).map (Int.castRingHom R) := by
  ext p q
  simp only [compound2,minor2,map_apply,Int.coe_castRingHom,Int.cast_sub,Int.cast_mul]

theorem c2norm_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) {b : ℤ}
    (hb : 0 ≤ b) (h : ∀ q : Pair n, ∑ p : Pair n, |compound2 M p q| ≤ b) :
    c2norm M ≤ b := by
  have hn (q : Pair n) : (∑ p : Pair n, (compound2 M p q).natAbs) ≤ b.toNat := by
    have hh := h q
    rw [← Int.toNat_of_nonneg hb] at hh
    have hx : (∑ p : Pair n, ((compound2 M p q).natAbs : ℤ)) ≤ (b.toNat : ℤ) := by
      simpa only [Int.natCast_natAbs] using hh
    exact_mod_cast hx
  have hh : (univ.sup fun q : Pair n => ∑ p : Pair n, (compound2 M p q).natAbs : ℕ) ≤ b.toNat :=
    Finset.sup_le fun q _ => hn q
  have hh' : c2norm M ≤ (b.toNat : ℤ) := by
    unfold c2norm
    exact_mod_cast hh
  simpa only [Int.toNat_of_nonneg hb] using hh'

theorem c2norm_mul_le {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) :
    c2norm (M*N) ≤ c2norm M * c2norm N := by
  apply c2norm_le _ (mul_nonneg (c2norm_nonneg M) (c2norm_nonneg N))
  intro q
  rw [compound2_mul]
  calc
    ∑ p : Pair n, |(compound2 M * compound2 N) p q|
      ≤ ∑ p : Pair n, ∑ r : Pair n, |compound2 M p r| * |compound2 N r q| := by
        apply sum_le_sum
        intro p _
        rw [Matrix.mul_apply]
        exact (abs_sum_le_sum_abs ..).trans_eq (by simp [abs_mul])
    _ = ∑ r : Pair n, (∑ p : Pair n, |compound2 M p r|) * |compound2 N r q| := by
      rw [sum_comm]
      simp only [sum_mul]
    _ ≤ ∑ r : Pair n, c2norm M * |compound2 N r q| :=
      sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (c2col_le M r) (abs_nonneg _)
    _ = c2norm M * ∑ r : Pair n, |compound2 N r q| := (mul_sum ..).symm
    _ ≤ c2norm M * c2norm N := mul_le_mul_of_nonneg_left (c2col_le N q) (c2norm_nonneg M)

/-- The induced ℓ¹ estimate over either real or complex scalars. -/
theorem norm_wedge_bound {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → 𝕜) :
    (∑ p : Pair n, ‖wedge (M.map (Int.castRingHom 𝕜) *ᵥ x)
      (M.map (Int.castRingHom 𝕜) *ᵥ y) p‖) ≤
    (c2norm M : ℝ) * ∑ p : Pair n, ‖wedge x y p‖ := by
  rw [wedge_mul,compound2_map_int]
  have hc (q : Pair n) : (∑ p : Pair n, ‖((compound2 M p q : ℤ) : 𝕜)‖) ≤ (c2norm M : ℝ) := by
    have h := c2col_le M q
    simp only [norm_intCast_eq_abs_mul_norm_one, norm_one, mul_one]
    exact_mod_cast h
  calc
    (∑ p : Pair n, ‖((compound2 M).map (Int.castRingHom 𝕜) *ᵥ wedge x y) p‖)
      ≤ ∑ p : Pair n, ∑ q : Pair n, ‖((compound2 M p q : ℤ) : 𝕜)‖ * ‖wedge x y q‖ := by
        apply sum_le_sum
        intro p _
        simp only [mulVec,dotProduct,map_apply,Int.coe_castRingHom]
        exact (norm_sum_le ..).trans_eq (by simp only [norm_mul])
    _ = ∑ q : Pair n, (∑ p : Pair n, ‖((compound2 M p q : ℤ) : 𝕜)‖) * ‖wedge x y q‖ := by
      rw [sum_comm]
      simp only [sum_mul]
    _ ≤ ∑ q : Pair n, (c2norm M : ℝ) * ‖wedge x y q‖ :=
      sum_le_sum fun q _ => mul_le_mul_of_nonneg_right (hc q) (norm_nonneg _)
    _ = (c2norm M : ℝ) * ∑ q : Pair n, ‖wedge x y q‖ := (mul_sum ..).symm

theorem complex_wedge_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℂ) :
    (∑ p : Pair n, ‖wedge (M.map (Int.castRingHom ℂ) *ᵥ x)
      (M.map (Int.castRingHom ℂ) *ᵥ y) p‖) ≤
    (c2norm M : ℝ) * ∑ p : Pair n, ‖wedge x y p‖ := norm_wedge_bound M x y

theorem real_wedge_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (x y : Fin n → ℝ) :
    (∑ p : Pair n, |wedge (M.map (Int.castRingHom ℝ) *ᵥ x)
      (M.map (Int.castRingHom ℝ) *ᵥ y) p|) ≤
    (c2norm M : ℝ) * ∑ p : Pair n, |wedge x y p| := by
  simpa only [Real.norm_eq_abs] using norm_wedge_bound M x y

end Sadic
