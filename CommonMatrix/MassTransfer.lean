import CommonMatrix.Compactness
import CommonMatrix.VolumeCompactness
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing a finite system of mass bounds from recurrent points to all points

This is the actual weighted-maximum argument needed by the common-matrix
proof. The geometric set equation is an explicit input; it is not defined to
hold by giving a new name to the desired spectral conclusion.
-/

open Set Finset Filter Topology

namespace CommonMatrix

variable {X A : Type*} [Fintype A] [Nonempty A]

noncomputable def maxMass (v : X → A → ℝ) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (v x)

theorem le_maxMass (v : X → A → ℝ) (x : X) (i : A) :
    v x i ≤ maxMass v x :=
  Finset.le_sup' (v x) (Finset.mem_univ i)

theorem maxMass_le (v : X → A → ℝ) (x : X) {c : ℝ}
    (h : ∀ i, v x i ≤ c) : maxMass v x ≤ c :=
  (Finset.sup'_le_iff Finset.univ_nonempty (v x)).mpr (fun i _ => h i)

variable [TopologicalSpace X]

theorem upperSemicontinuous_maxMass {v : X → A → ℝ}
    (hv : ∀ i, UpperSemicontinuous (fun x => v x i)) :
    UpperSemicontinuous (maxMass v) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro r
  have he : {x | maxMass v x < r} = ⋂ i : A, {x | v x i < r} := by
    ext x
    simp only [maxMass, Finset.sup'_lt_iff, Finset.mem_univ, forall_true_left,
      mem_ofPred_eq, mem_iInter]
  change IsOpen {x | maxMass v x < r}
  rw [he]
  exact isOpen_iInter_of_finite fun i => (hv i).isOpen_preimage r

omit [TopologicalSpace X] in
/-- A stochastic averaging inequality makes the largest coordinate
nondecreasing along the parameter map. -/
theorem maxMass_le_step (T : X → X) (P : A → A → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (v : X → A → ℝ)
    (hstep : ∀ x i, v x i ≤ ∑ j, P i j * v (T x) j) :
    ∀ x, maxMass v x ≤ maxMass v (T x) := by
  intro x
  apply maxMass_le
  intro i
  calc
    v x i ≤ ∑ j, P i j * v (T x) j := hstep x i
    _ ≤ ∑ j, P i j * maxMass v (T x) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (le_maxMass v (T x) j) (hP i j)
    _ = maxMass v (T x) := by rw [← Finset.sum_mul, hrow i, one_mul]

variable [CompactSpace X] [T2Space X]

/-- A substochastic mass inequality normalized by a positive Perron vector
extends upper mass bounds from recurrent points to every point. -/
theorem mass_le_of_recurrent
    (T : X → X) (hT : Continuous T)
    (M : A → A → ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (f : A → ℝ) (hf : ∀ i, 0 < f i)
    (β : ℝ) (hβ : 0 < β) (heigen : ∀ i, ∑ j, M i j * f j = β * f i)
    (m : X → A → ℝ) (hm : ∀ i, UpperSemicontinuous (fun x => m x i))
    (hstep : ∀ x i, m x i ≤ β⁻¹ * ∑ j, M i j * m (T x) j)
    (hrec : ∀ x, RecurrentPoint T x → ∀ i, m x i ≤ f i) :
    ∀ x i, m x i ≤ f i := by
  let v : X → A → ℝ := fun x i => m x i / f i
  let P : A → A → ℝ := fun i j => (M i j * f j) / (β * f i)
  have hP (i j : A) : 0 ≤ P i j :=
    div_nonneg (mul_nonneg (hM i j) (hf j).le) (mul_pos hβ (hf i)).le
  have hrow (i : A) : ∑ j, P i j = 1 := by
    simp only [P, div_eq_mul_inv, ← Finset.sum_mul, heigen i]
    exact mul_inv_cancel₀ (mul_pos hβ (hf i)).ne'
  have hnorm (x : X) (i : A) :
      (β⁻¹ * ∑ j, M i j * m (T x) j) / f i = ∑ j, P i j * v (T x) j := by
    simp only [P, v, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [(hf i).ne', (hf j).ne', hβ.ne']
  have hvs (x : X) (i : A) : v x i ≤ ∑ j, P i j * v (T x) j := by
    rw [← hnorm]
    exact div_le_div_of_nonneg_right (hstep x i) (hf i).le
  have hu : UpperSemicontinuous (maxMass v) :=
    upperSemicontinuous_maxMass fun i => upperSemicontinuous_div_pos_const (hm i) (hf i)
  have hb : ∀ x, maxMass v x ≤ 1 :=
    upperSemicontinuous_le_of_recurrent hT hu (maxMass_le_step T P hP hrow v hvs)
      (fun x hx => maxMass_le v x fun i => (div_le_one (hf i)).mpr (hrec x hx i))
  intro x i
  exact (div_le_one (hf i)).mp ((le_maxMass v x i).trans (hb x))

/-- A matching lower bound on the total mass forces equality of every
coordinate, once the previous upper bound has been proved. -/
theorem mass_eq_of_recurrent
    (T : X → X) (hT : Continuous T)
    (M : A → A → ℝ) (hM : ∀ i j, 0 ≤ M i j)
    (f : A → ℝ) (hf : ∀ i, 0 < f i)
    (β : ℝ) (hβ : 0 < β) (heigen : ∀ i, ∑ j, M i j * f j = β * f i)
    (m : X → A → ℝ) (hm : ∀ i, UpperSemicontinuous (fun x => m x i))
    (hstep : ∀ x i, m x i ≤ β⁻¹ * ∑ j, M i j * m (T x) j)
    (hrec : ∀ x, RecurrentPoint T x → ∀ i, m x i ≤ f i)
    (hlower : ∀ x, ∑ i, f i ≤ ∑ i, m x i) :
    ∀ x i, m x i = f i := by
  have hle := mass_le_of_recurrent T hT M hM f hf β hβ heigen m hm hstep hrec
  intro x i
  have hs : (∑ j, m x j) = ∑ j, f j :=
    le_antisymm (Finset.sum_le_sum fun j _ => hle x j) (hlower x)
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ => hle x j)).mp hs i (Finset.mem_univ i)

end CommonMatrix
