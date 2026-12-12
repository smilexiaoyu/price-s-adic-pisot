import Powers.Alphabet

/-! Measurable transport of the original two-sided system under an alphabet bijection. -/
open Price Price.Directive MeasureTheory
noncomputable section
namespace Sadic

private theorem pure_conjugate {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → X} {R : Y → Y} (e : X ≃ᵐ Y) (hT : Measurable T)
    (he : ∀ x, e (T x) = R (e x)) (hp : PureSystem R) : PureSystem T := by
  obtain ⟨ν,hν,hR,hu⟩ := hp
  let μ := ν.map e.symm
  let _ := hν
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr hν
  let _ := hμ
  have hs : MeasurePreserving e.symm ν μ := ⟨e.symm.measurable,rfl⟩
  have hf : MeasurePreserving e μ ν := hs.symm e.symm
  have hcomm : Function.Semiconj e.symm R T := by
    intro y
    apply e.injective
    simpa only [e.apply_symm_apply] using (he (e.symm y)).symm
  have hpres : MeasurePreserving T μ μ := hs.of_semiconj hR.2.choose hcomm hT
  refine ⟨μ,hμ,?_,?_⟩
  · exact spectrum_of_inverse inferInstance hpres hf hs
      (Filter.Eventually.of_forall e.symm_apply_apply) he hR
  · intro η hη hηT
    have hν' : IsProbabilityMeasure (η.map e) :=
      (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr hη
    have ht : MeasurePreserving R (η.map e) (η.map e) :=
      (e.measurable.measurePreserving η).of_semiconj hηT he hR.2.choose.measurable
    have hh := hu (η.map e) hν' ht
    have hh' := congrArg (fun ρ : Measure Y => ρ.map e.symm) hh
    simpa only [MeasurableEquiv.map_symm_map] using hh'

variable {A B : Type*}

theorem rename_back (e : A ≃ B) (σ : Price.Directive.Seq A) :
    Powers.rename e.symm (Powers.rename e σ) = σ := by
  funext s a
  simp [Powers.rename,List.map_map]

theorem rename_space_mem (e : A ≃ B) (σ : Price.Directive.Seq A) (s : ℕ)
    (x : space σ s) : (fun i => e (x.val i)) ∈ space (Powers.rename e σ) s := by
  intro z m
  simpa only [window,List.map_ofFn,Function.comp_def] using Powers.rename_language e σ s (x.property z m)

variable [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B] [DiscreteTopology B]

def renameSpace (e : A ≃ B) (σ : Price.Directive.Seq A) (s : ℕ) :
    space σ s ≃ₜ space (Powers.rename e σ) s where
  toFun x := ⟨fun i => e (x.val i),rename_space_mem e σ s x⟩
  invFun y := ⟨fun i => e.symm (y.val i),by
    have hh := rename_space_mem e.symm (Powers.rename e σ) s y
    rw [rename_back] at hh
    exact hh⟩
  left_inv x := by ext i; exact e.symm_apply_apply _
  right_inv y := by ext i; exact e.apply_symm_apply _
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_of_discreteTopology.comp
      ((continuous_apply i).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_of_discreteTopology.comp
      ((continuous_apply i).comp continuous_subtype_val)

variable [Fintype A] [Fintype B]
variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]

theorem pure_of_rename (e : A ≃ B) (σ : Price.Directive.Seq A) (s : ℕ)
    (hp : PureSystem (shift (Powers.rename e σ) s)) : PureSystem (shift σ s) := by
  apply pure_conjugate (renameSpace e σ s).toMeasurableEquiv
    (shift σ s).continuous.measurable _ hp
  intro x
  ext i
  rfl

end Sadic
