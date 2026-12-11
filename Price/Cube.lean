import Price.Mass

/-! # Reduction modulo one does not increase volume -/
open MeasureTheory Set Filter Topology
noncomputable section
namespace Price
variable {A : Type*}

def torusMap (u : A → ℝ) : UnitAddTorus A := fun i => (u i : UnitAddCircle)

theorem continuous_torusMap : Continuous (torusMap (A := A)) :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

def unitCube (A : Type*) : Set (A → ℝ) := univ.pi fun _ => Ioc (0 : ℝ) (0+1)

variable [Fintype A]

theorem pushCube : MeasurePreserving (torusMap (A := A)) (volume.restrict (unitCube A))
    (haar A) := by
  have ho : MeasurePreserving (fun x : ℝ => (x : UnitAddCircle))
      (volume.restrict (Ioc (0 : ℝ) (0+1))) AddCircle.haarAddCircle := by
    have hh := AddCircle.measurePreserving_mk 1 0
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul] at hh
    exact hh
  unfold unitCube
  rw [volume_pi, Measure.restrict_pi_pi]
  exact measurePreserving_pi (fun _ : A => volume.restrict (Ioc (0 : ℝ) (0+1)))
    (fun _ => AddCircle.haarAddCircle) (fun _ => ho)

theorem haar_image_le {K : Set (A → ℝ)} (hk : IsCompact K) :
    haar A (torusMap '' K) ≤ volume K := by
  let z (v : A → ℤ) (i : A) := (v i : ℝ)
  let B (v : A → ℤ) := K ∩ (fun x => x + -z v) ⁻¹' unitCube A
  have hm : MeasurableSet (unitCube A) :=
    MeasurableSet.pi (countable_univ) (fun _ _ => measurableSet_Ioc)
  have hb (v : A → ℤ) : MeasurableSet (B v) :=
    hk.isClosed.measurableSet.inter (hm.preimage (measurable_add_const _))
  have hd : Pairwise (Function.onFun Disjoint B) := by
    intro v w hvw
    apply disjoint_left.mpr
    intro x hx hy
    apply hvw
    funext i
    have hi : x i - (v i : ℝ) ∈ Ioc (0 : ℝ) (0+1) := hx.2 i (mem_univ i)
    have hj : x i - (w i : ℝ) ∈ Ioc (0 : ℝ) (0+1) := hy.2 i (mem_univ i)
    have h₁ : v i < w i + 1 := by exact_mod_cast
      (show (v i : ℝ) < w i + 1 by linarith [hi.1,hj.2])
    have h₂ : w i < v i + 1 := by exact_mod_cast
      (show (w i : ℝ) < v i + 1 by linarith [hi.2,hj.1])
    omega
  have hi : torusMap ⁻¹' (torusMap '' K) ∩ unitCube A ⊆
      ⋃ v, (fun x => x + z v) ⁻¹' B v := by
    rintro x ⟨⟨y,hy,he⟩,hx⟩
    have he' (i : A) : ∃ k : ℤ, (k : ℝ) = y i - x i := by
      have heq : ((y i - x i : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub,sub_eq_zero]
        exact congrFun he i
      simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff _).mp heq
    choose v hv using he'
    have ht : x + z v = y := by funext i; simp [z,hv]
    apply mem_iUnion.mpr
    refine ⟨v,show x + z v ∈ B v from ⟨ht.symm ▸ hy,?_⟩⟩
    exact show x + z v + -z v ∈ unitCube A by simpa using hx
  have hs := (hk.image continuous_torusMap).isClosed.measurableSet
  rw [← pushCube.measure_preimage hs.nullMeasurableSet,
    Measure.restrict_apply (continuous_torusMap.measurable hs)]
  refine (measure_mono hi).trans ((measure_iUnion_le _).trans ?_)
  simp only [measure_preimage_add_right]
  rw [← measure_iUnion hd hb]
  exact measure_mono (iUnion_subset fun _ => inter_subset_left)

namespace Directive
variable [DecidableEq A]

def dropCoord (p : A) (y : UnitAddTorus A) : UnitAddTorus (Coord p) := fun i => y i.val

theorem preserving_drop (p : A) :
    MeasurePreserving (dropCoord p) (haar A) (haar (Coord p)) := by
  let _ : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  have hh := measurePreserving_piEquivPiSubtypeProd (α := fun _ : A => UnitAddCircle)
    (fun _ => volume) (fun a => a ≠ p)
  exact measurePreserving_fst.comp hh

end Directive
end Price
