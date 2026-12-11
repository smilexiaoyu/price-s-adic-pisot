import Price.Conclusion

/-! # Coordinates on the sum-zero plane and volumes of the Rauzy tiles -/
open Matrix MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

def chart (p : A) (v : A → ℝ) : Coord p → ℝ := fun i => v i.val

def PRIC.flat (h : PRIC σ a b) (p i : A) : Set (Coord p → ℝ) :=
  chart p '' tile (h.freq 0) (h.origin 0) i

theorem PRIC.flat_compact (h : PRIC σ a b) (p i : A) : IsCompact (h.flat p i) :=
  (h.compact_tile _ _).image (continuous_pi fun _ => continuous_apply _)

theorem PRIC.flat_cover (h : PRIC σ a b) (p : A) (x : Coord p → ℝ) :
    ∃ t : A × (Coord p → ℤ), x + castVec t.2 ∈ h.flat p t.1 := by
  have hm : torusMap x ∈ ⋃ i, cell p (h.freq 0) (h.origin 0) i := by
    rw [h.cell_cover]; exact mem_univ _
  obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp hm
  have hh (j : Coord p) : ∃ z : ℤ, (z : ℝ) = y j.val - x j := by
    have heq : ((y j.val - x j : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub,sub_eq_zero]
      exact congrFun he j
    simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff _).mp heq
  choose z hz using hh
  exact ⟨(i,z),y,hy,by funext j; simp [chart,castVec,hz]⟩

private def packRow (p : A) : Matrix A A ℝ :=
  1 + replicateCol Unit (vertical p) * replicateRow Unit ((fun _ : A => (1:ℝ)) - vertical p)

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem packRow_det (p : A) : (packRow p).det = 1 := by
  rw [packRow,det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,vertical,mul_ite]

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem packRow_apply (p : A) (u : A → ℝ) (i : A) :
    (packRow p *ᵥ u) i = if i = p then ∑ j, u j else u i := by
  rw [packRow,add_mulVec,one_mulVec,Pi.add_apply]
  by_cases he : i = p
  · subst i
    simp [mulVec,dotProduct,Matrix.mul_apply,replicateCol_apply,replicateRow_apply,
      vertical,sub_mul,ite_mul,Finset.sum_sub_distrib]
  · simp [mulVec,dotProduct,Matrix.mul_apply,replicateCol_apply,replicateRow_apply,vertical,he]

theorem PRIC.flat_le_band (h : PRIC σ a b) (p i : A) :
    volume (h.flat p i) ≤ volume (h.band 0 i) := by
  let f := h.freq 0
  let T := packRow p * shear p f
  let J := {j : A // ¬ j ≠ p}
  let P := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : A => ℝ) (fun j => j ≠ p)
  have hP : MeasurePreserving P volume (volume.prod volume) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : A => (volume : Measure ℝ)) (fun j => j ≠ p)
  have hsub : P ⁻¹' (h.flat p i ×ˢ unitCube J) ⊆ T.toLin' '' (h.band 0 i) := by
    intro x hx
    obtain ⟨⟨v,hv,he⟩,ht⟩ := hx
    have hf : ∑ a, f a = 1 := h.freq_sum (h.freq_spec 0)
    have h0 := h.tile_zero_sum _ _ hv
    have ht' : x p ∈ Ioc (0:ℝ) (0+1) := ht ⟨p,not_not.mpr rfl⟩ (mem_univ _)
    refine ⟨v + x p • f,⟨v,hv,x p,⟨ht'.1.le,by simpa using ht'.2⟩,rfl⟩,?_⟩
    change T *ᵥ (v + x p • f) = x
    dsimp only [T]
    rw [← mulVec_mulVec,shear_prism p f v (x p) hf h0]
    funext j
    rw [packRow_apply]
    by_cases hj : j = p
    · subst j
      simp [Pi.add_apply,Finset.sum_add_distrib,h0,vertical]
    · rw [ite_eq_right hj]
      simpa [vertical,hj] using (show v j = x j from congrFun he ⟨j,hj⟩)
  have hm : MeasurableSet (unitCube J) :=
    MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioc)
  have hv : volume (unitCube J) = 1 := by simp [unitCube,volume_pi_pi,Real.volume_Ioc]
  have hle := measure_mono (μ := volume) hsub
  rw [hP.measure_preimage (((h.flat_compact p i).isClosed.measurableSet.prod hm).nullMeasurableSet),
    Measure.prod_prod,hv,mul_one,Measure.addHaar_image_linearMap,LinearMap.det_toLin',
    show T.det = 1 by rw [show T = packRow p * shear p f from rfl,det_mul,packRow_det,
      det_shear p f (h.freq_sum (h.freq_spec 0)),one_mul],abs_one,ENNReal.ofReal_one,one_mul] at hle
  exact hle

end Price.Directive
