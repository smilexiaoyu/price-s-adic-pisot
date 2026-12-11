import Price.Cube

/-! # Positive overlap among lattice translates -/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace Price.Directive

variable {A : Type*} [Fintype A]

private def latticeVec (v : A → ℤ) : A → ℝ := fun a => (v a : ℝ)

/-- Cutting a set by lattice boxes and translating each piece into the unit cube
preserves its total volume. -/
private theorem sum_cube_pieces (K : Set (A → ℝ)) (hK : IsCompact K) :
    ∑' v : A → ℤ, volume (unitCube A ∩ (fun x => x + latticeVec v) ⁻¹' K) = volume K := by
  classical
  let box (v : A → ℤ) := (fun x => x + -latticeVec v) ⁻¹' unitCube A
  have hbox (x : A → ℝ) (v : A → ℤ) :
      x ∈ box v ↔ ∀ a, ⌈x a⌉ = v a + 1 := by
    simp only [box, mem_preimage, unitCube, mem_pi, mem_univ, true_implies, mem_Ioc,
      Pi.add_apply, Pi.neg_apply, latticeVec, Int.ceil_eq_iff, Int.cast_add, Int.cast_one]
    constructor <;> intro h a <;> obtain ⟨hl, hr⟩ := h a <;> constructor <;> linarith
  have cover : (⋃ v, box v ∩ K) = K := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_right)
    intro x hx
    exact mem_iUnion.mpr ⟨fun a => ⌈x a⌉ - 1, (hbox _ _).mpr (by simp), hx⟩
  have disj : Pairwise (Function.onFun Disjoint (fun v => box v ∩ K)) := by
    intro v w hvw
    apply disjoint_left.mpr
    intro x hx hy
    apply hvw
    funext a
    exact add_right_cancel (((hbox x v).mp hx.1 a).symm.trans ((hbox x w).mp hy.1 a))
  have hm : MeasurableSet (unitCube A) :=
    MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioc)
  conv_rhs => rw [← cover, measure_iUnion disj (fun v =>
    (hm.preimage (measurable_add_const (-latticeVec v))).inter hK.isClosed.measurableSet)]
  apply tsum_congr
  intro v
  rw [← measure_preimage_add_right volume (latticeVec v) (box v ∩ K)]
  congr 1
  ext x
  simp [box]

/-- A family of compact sets of total volume greater than one has a positive-volume
overlap after an integer translation, with distinct labels or a nonzero shift. -/
theorem lattice_packing (S : A → Set (A → ℝ)) (hc : ∀ i, IsCompact (S i))
    (hv : 1 < ∑ i, volume.real (S i)) :
    ∃ (j k : A) (z : A → ℤ), (z ≠ 0 ∨ j ≠ k) ∧
      0 < volume (S j ∩ ((fun x : A → ℝ => (fun a => (z a : ℝ)) + x) ⁻¹' S k)) := by
  classical
  by_contra h
  let piece (p : A × (A → ℤ)) := unitCube A ∩ (fun x => x + latticeVec p.2) ⁻¹' S p.1
  have hm : MeasurableSet (unitCube A) :=
    MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioc)
  have disj : Pairwise (Function.onFun (AEDisjoint volume) piece) := by
    rintro ⟨j, v⟩ ⟨k, w⟩ hne
    have distinct : w - v ≠ 0 ∨ j ≠ k := by
      by_contra! he
      exact hne (Prod.ext he.2 (sub_eq_zero.mp he.1).symm)
    let overlap := S j ∩ (fun y => latticeVec (w - v) + y) ⁻¹' S k
    have null : volume overlap = 0 := by
      apply nonpos_iff_eq_zero.mp (le_of_not_gt _)
      exact fun hp => h ⟨j, k, w - v, distinct, hp⟩
    apply measure_mono_null (t := (fun x => x + latticeVec v) ⁻¹' overlap) _ (by
      rw [measure_preimage_add_right, null])
    intro x hx
    refine ⟨hx.1.2, ?_⟩
    have shift : latticeVec (w - v) + (x + latticeVec v) = x + latticeVec w := by
      funext a
      simp only [latticeVec, Pi.add_apply, Pi.sub_apply, Int.cast_sub]
      ring
    change latticeVec (w - v) + (x + latticeVec v) ∈ S k
    rw [shift]
    exact hx.2.2
  have bound : (∑ i, volume (S i)) ≤ 1 := calc
    _ = ∑' p : A × (A → ℤ), volume (piece p) := by
      rw [tsum_prod (f := fun i v => volume (piece (i, v))), tsum_fintype]
      exact Finset.sum_congr rfl (fun i _ => (sum_cube_pieces _ (hc i)).symm)
    _ = volume (⋃ p, piece p) := (measure_iUnion₀ disj (fun p => (hm.inter
      ((hc p.1).isClosed.measurableSet.preimage (measurable_add_const _))).nullMeasurableSet)).symm
    _ ≤ volume (unitCube A) := measure_mono (iUnion_subset fun _ => inter_subset_left)
    _ = 1 := by simp [unitCube, volume_pi_pi, Real.volume_Ioc]
  have hr := ENNReal.toReal_mono ENNReal.one_ne_top bound
  rw [ENNReal.toReal_sum (fun i _ => (hc i).measure_ne_top), ENNReal.toReal_one] at hr
  exact hv.not_ge hr

end Price.Directive
