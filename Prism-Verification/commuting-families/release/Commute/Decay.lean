import Commute.Products
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Uniform transverse decay from commuting generators.
Separate one index at a time. Only absolute column errors, never word orders,
are convolved. -/

open Matrix Finset CommonMatrix Price.Directive
noncomputable section
namespace Twin

variable {A J : Type*} [Fintype A]

def err (f : A → ℝ) (X : Matrix A A ℤ) : Matrix A A ℝ :=
  Matrix.of fun i j => (X i j : ℝ) - (∑ k, (X k j : ℝ)) * f i

def mass (f : A → ℝ) (X : Matrix A A ℤ) := ∑ i, ∑ j, |err f X i j|

theorem mass_nn (f : A → ℝ) (X : Matrix A A ℤ) : 0 ≤ mass f X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem err_le (f : A → ℝ) (X : Matrix A A ℤ) (i j : A) :
    |err f X i j| ≤ mass f X :=
  (single_le_sum (fun j _ => abs_nonneg (err f X i j)) (mem_univ j)).trans
    (single_le_sum (fun i _ => sum_nonneg fun j _ => abs_nonneg (err f X i j)) (mem_univ i))

theorem err_action (f : A → ℝ) (X : Matrix A A ℤ) (v : A → ℝ) (i : A) :
    (err f X *ᵥ v) i =
      ((X.map (Int.castRingHom ℝ)) *ᵥ v) i -
      (∑ k, ((X.map (Int.castRingHom ℝ)) *ᵥ v) k) * f i := by
  simp only [err,Matrix.of_apply,mulVec,dotProduct,Matrix.map_apply,Int.coe_castRingHom,
    sub_mul,sum_sub_distrib]
  congr 1
  rw [sum_comm (f := fun k j => (X k j : ℝ) * v j),sum_mul]
  apply sum_congr rfl
  intro j _
  rw [← sum_mul]
  ring

theorem err_vec (f : A → ℝ) (X : Matrix A A ℤ) (z : A → ℤ) (i : A) :
    piVec f (X *ᵥ z) i = (err f X *ᵥ (fun j => (z j : ℝ))) i := by
  rw [err_action]
  simp [piVec,mulVec,dotProduct]

theorem err_mul {f : A → ℝ} {X : Matrix A A ℤ} (hn : ∑ i, f i = 1)
    {b : ℝ} (h : (X.map (Int.castRingHom ℝ)) *ᵥ f = b • f) (Y : Matrix A A ℤ) :
    err f (X*Y) = err f X * err f Y := by
  have hz : err f X *ᵥ f = 0 := by
    ext i
    rw [err_action,h]
    simp [← mul_sum,hn]
  ext i j
  let v : A → ℝ := fun k => (Y k j : ℝ)
  have he : (err f Y).col j = v - (∑ k, v k) • f := by
    ext k
    change (Y k j : ℝ) - (∑ k, (Y k j : ℝ)) * f k = _
    rfl
  change err f (X*Y) i j = (err f X *ᵥ (err f Y).col j) i
  rw [he,mulVec_sub,mulVec_smul,hz,smul_zero,sub_zero,err_action]
  simp [err,mulVec,dotProduct,Matrix.mul_apply,v]

theorem mass_mul {f : A → ℝ} {X : Matrix A A ℤ} (hn : ∑ i, f i = 1)
    {b : ℝ} (h : (X.map (Int.castRingHom ℝ)) *ᵥ f = b • f) (Y : Matrix A A ℤ) :
    mass f (X*Y) ≤ mass f X * mass f Y := by
  unfold mass
  rw [err_mul hn h,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  apply le_trans (b := ∑ j, ∑ k, |err f X i k| * |err f Y k j|)
  · refine sum_le_sum fun j _ => ?_
    rw [Matrix.mul_apply]
    simpa only [abs_mul] using abs_sum_le_sum_abs (fun k => err f X i k * err f Y k j) univ
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (fun i _ => sum_nonneg fun j _ => abs_nonneg (err f Y i j)) (mem_univ k))
    (abs_nonneg _)

variable [DecidableEq A]

theorem eig_pow {f : A → ℝ} {X : Matrix A A ℤ} {b : ℝ}
    (h : X.map (Int.castRingHom ℝ) *ᵥ f = b • f) (a : ℕ) :
    (X ^ a).map (Int.castRingHom ℝ) *ᵥ f = b ^ a • f := by
  have e := map_pow (Int.castRingHom ℝ).mapMatrix X a
  simp only [RingHom.mapMatrix_apply] at e
  rw [e]
  clear e
  induction a with
  | zero => simp
  | succ a ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,h,smul_smul,pow_succ]

namespace Bank
variable (F : Bank A J)

/-- Each finite support has a single summable envelope, independent of the order. -/
theorem bound_on {f : A → ℝ} (hn : ∑ i, f i = 1)
    (he : ∀ j, ∃ b : ℝ, (F.M j).map (Int.castRingHom ℝ) *ᵥ f = b • f)
    (hs : ∀ j, Summable fun a : ℕ => mass f (F.M j ^ a)) (S : Finset J) :
    ∃ U : ℕ → ℝ, (∀ n, 0 ≤ U n) ∧ Summable U ∧
      ∀ l : List J, (∀ x ∈ l, x ∈ S) → mass f (F.P l) ≤ U l.length := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun a => if a = 0 then mass f 1 else 0,fun a => by
      dsimp only; split <;> simp [mass_nn],summable_of_ne_finset_zero (s := {0}) ?_,?_⟩
    · intro n h
      simp_all
    · intro l h
      cases l with
      | nil => simp
      | cons i l => exact False.elim (notMem_empty _ (h i (by simp)))
  | @insert j S _ ih =>
    obtain ⟨U,hU,hsU,hb⟩ := ih
    let V (a : ℕ) := mass f (F.M j ^ a)
    have hV (a) : 0 ≤ V a := mass_nn .. 
    have hsV : Summable V := hs j
    refine ⟨fun n => ∑ a ∈ range (n+1), V a * U (n-a), fun n =>
      sum_nonneg (fun a _ => mul_nonneg (hV a) (hU _)),
      summable_sum_mul_range_of_summable_norm' hsV.norm hsV hsU.norm hsU,?_⟩
    intro l hl
    obtain ⟨a,u,hu,ha,h⟩ := F.split_index j S l hl
    obtain ⟨b,he'⟩ := he j
    apply le_trans _ (single_le_sum (f := fun a => V a * U (l.length-a))
      (fun i _ => mul_nonneg (hV i) (hU _)) (mem_range.mpr (show a < l.length+1 by omega)))
    rw [h,show l.length-a = u.length by omega]
    exact (mass_mul hn (eig_pow he' a) _).trans (mul_le_mul_of_nonneg_left (hb u hu) (hV a))

end Bank
end Twin
