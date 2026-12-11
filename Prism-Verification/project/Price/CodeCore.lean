/-
Copyright (c) 2026. Released under Apache 2.0 license as described in the file LICENSE.
-/
import Price.Lift
import Price.CodeHaar
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # The coding conclusion of PRICE, section 11

The index type of coordinates can be natural or integer time. Only the target dynamics
must be invertible. The inverse on the conull core is constructed from compact fibers.
-/

open Set Filter MeasureTheory Function Topology

namespace Price

/-- Geometric factor and coding data. For a one-sided shift take `time n = (n : ℤ)`,
and for its two-sided extension take `time = id`. -/
structure PhaseCoding (X Y A I : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  phase : X → Y
  continuous_phase : Continuous phase
  onto : Surjective phase
  shift : X → X
  continuous_shift : Continuous shift
  rotation : Y ≃ₜ Y
  intertwines : ∀ x, phase (shift x) = rotation (phase x)
  cell : A → Set Y
  closed_cell : ∀ a, IsClosed (cell a)
  word : X → I → A
  separates : Injective word
  time : I → ℤ
  visits : ∀ x i, (rotation ^ time i) (phase x) ∈ cell (word x i)

namespace PhaseCoding

variable {X Y A I : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (C : PhaseCoding X Y A I)

/-- At most one closed cell contains this phase. Coverage at every phase follows from
surjectivity and the coding relation in the usual shift model. -/
def regular : Set Y := ⋂ (a : A) (b : A) (_ : a ≠ b), (C.cell a ∩ C.cell b)ᶜ

/-- All integer translates avoid all pairwise ambiguities. -/
def core : Set Y := ⋂ n : ℤ, (C.rotation ^ n) ⁻¹' C.regular

theorem mem_core {y : Y} : y ∈ C.core ↔ ∀ n : ℤ, (C.rotation ^ n) y ∈ C.regular := by
  simp [core]

theorem rotation_mem_core_iff (y : Y) : C.rotation y ∈ C.core ↔ y ∈ C.core := by
  have step (n : ℤ) : (C.rotation ^ n) (C.rotation y) = (C.rotation ^ (n + 1)) y := by
    rw [zpow_add_one, Homeomorph.mul_apply]
  rw [C.mem_core, C.mem_core]
  constructor
  · intro h n
    simpa only [step, sub_add_cancel] using h (n - 1)
  · intro h n
    rw [step]
    exact h _

theorem fiber_unique {x x' : X} (hg : C.phase x ∈ C.core)
    (he : C.phase x = C.phase x') : x = x' := by
  apply C.separates
  funext i
  by_contra hn
  have hr := C.mem_core.mp hg (C.time i)
  have hdis := mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hr (C.word x i)) (C.word x' i)) hn
  exact hdis ⟨C.visits x i, he ▸ C.visits x' i⟩

/-- Choice is used only for existence inside the fiber. On the core the value is forced. -/
noncomputable def select (y : C.core) : X := (C.onto y.val).choose

@[simp] theorem phase_select (y : C.core) : C.phase (C.select y) = y.val :=
  (C.onto y.val).choose_spec

theorem select_phase (x : X) (hx : C.phase x ∈ C.core) : C.select ⟨C.phase x, hx⟩ = x :=
  C.fiber_unique (by simpa using hx) (C.phase_select _)

section Decoder

variable (x₀ : X)

/-- A Borel extension of the unique inverse, with an arbitrary value off the core. -/
noncomputable def decode (y : Y) : X := by
  classical
  exact if hy : y ∈ C.core then C.select ⟨y, hy⟩ else x₀

theorem decode_of_mem {y : Y} (hy : y ∈ C.core) : C.decode x₀ y = C.select ⟨y, hy⟩ := by
  simp only [decode, dite_eq_left hy]

theorem phase_decode {y : Y} (hy : y ∈ C.core) : C.phase (C.decode x₀ y) = y := by
  rw [C.decode_of_mem x₀ hy, C.phase_select]

theorem decode_phase (x : X) (hx : C.phase x ∈ C.core) : C.decode x₀ (C.phase x) = x := by
  rw [C.decode_of_mem x₀ hx, C.select_phase]

theorem shift_decode {y : Y} (hy : y ∈ C.core) :
    C.shift (C.decode x₀ y) = C.decode x₀ (C.rotation y) := by
  have hRy := (C.rotation_mem_core_iff y).mpr hy
  apply C.fiber_unique
  · rw [C.intertwines, C.phase_decode x₀ hy]
    exact hRy
  · rw [C.intertwines, C.phase_decode x₀ hy, C.phase_decode x₀ hRy]

end Decoder

section Compact

variable [CompactSpace X] [T2Space Y]

/-- Closed images of compact sets identify all closed-set preimages of the inverse. -/
theorem continuous_select : Continuous C.select := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  have eqn : C.select ⁻¹' s = Subtype.val ⁻¹' (C.phase '' s) := by
    ext y
    constructor
    · exact fun hy => ⟨C.select y, hy, C.phase_select y⟩
    · rintro ⟨x, hx, he⟩
      have hxy : C.select y = x :=
        C.fiber_unique (by rw [C.phase_select]; exact y.property) ((C.phase_select y).trans he.symm)
      change C.select y ∈ s
      rwa [hxy]
  rw [eqn]
  exact (C.continuous_phase.isClosedMap s hs).preimage continuous_subtype_val

def toCore (x : C.phase ⁻¹' C.core) : C.core := ⟨C.phase x, x.property⟩

noncomputable def fromCore (y : C.core) : C.phase ⁻¹' C.core :=
  ⟨C.select y, show C.phase (C.select y) ∈ C.core from (C.phase_select y).symm ▸ y.property⟩

/-- On the indicated subspaces the factor is even a homeomorphism. -/
noncomputable def coreHomeomorph : (C.phase ⁻¹' C.core) ≃ₜ C.core where
  toFun := C.toCore
  invFun := C.fromCore
  left_inv x := Subtype.ext (C.select_phase x x.property)
  right_inv y := Subtype.ext (C.phase_select y)
  continuous_toFun := continuous_induced_rng.mpr (C.continuous_phase.comp continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.mpr C.continuous_select

end Compact

variable [MeasurableSpace Y] [BorelSpace Y] [Countable A]

theorem measurableSet_regular : MeasurableSet C.regular :=
  .iInter fun a => .iInter fun b => .iInter fun _ =>
    ((C.closed_cell a).measurableSet.inter (C.closed_cell b).measurableSet).compl

theorem measurableSet_core : MeasurableSet C.core :=
  .iInter fun n => (C.rotation ^ n).continuous.measurable C.measurableSet_regular

variable (ν : Measure Y)

/-- Degree one in the measure-theoretic form supplied by the geometric argument. -/
def NullOverlaps : Prop := ∀ a b, a ≠ b → ν (C.cell a ∩ C.cell b) = 0

omit [BorelSpace Y] in
theorem ae_regular (h : C.NullOverlaps ν) : ∀ᵐ y ∂ν, y ∈ C.regular := by
  simp only [regular, mem_iInter, ae_all_iff]
  intro a b hab
  exact ae_iff.mpr (by simpa using h a b hab)

omit [BorelSpace Y] in
private theorem preserving_pow (R : Y ≃ₜ Y) (hR : MeasurePreserving R ν ν) (n : ℕ) :
    MeasurePreserving (R ^ n) ν ν := by
  induction n with
  | zero => rw [pow_zero]; exact MeasurePreserving.id ν
  | succ n ih =>
    rw [pow_succ]
    exact ih.comp hR

omit [Countable A] in
theorem preserving_zpow (hR : MeasurePreserving C.rotation ν ν) (n : ℤ) :
    MeasurePreserving (C.rotation ^ n) ν ν := by
  cases n with
  | ofNat n => exact preserving_pow ν C.rotation hR n
  | negSucc n =>
    rw [zpow_negSucc]
    exact MeasurePreserving.symm (C.rotation ^ (n + 1)).toMeasurableEquiv
      (preserving_pow ν C.rotation hR _)

theorem ae_core (hR : MeasurePreserving C.rotation ν ν) (h : C.NullOverlaps ν) :
    ∀ᵐ y ∂ν, y ∈ C.core := by
  simp only [mem_core, ae_all_iff]
  exact fun n => (C.preserving_zpow ν hR n).quasiMeasurePreserving.ae (C.ae_regular ν h)

/-- Full-measure singleton fibers, including existence. -/
theorem ae_existsUnique_preimage (hR : MeasurePreserving C.rotation ν ν)
    (h : C.NullOverlaps ν) : ∀ᵐ y ∂ν, ∃! x, C.phase x = y := by
  filter_upwards [C.ae_core ν hR h] with y hy
  obtain ⟨x, rfl⟩ := C.onto y
  exact ⟨x, rfl, fun z hz => (C.fiber_unique hy hz.symm).symm⟩

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space Y]

/-- Measurable conjugacy domains with their induced Borel structures. -/
noncomputable def coreEquiv : (C.phase ⁻¹' C.core) ≃ᵐ C.core :=
  C.coreHomeomorph.toMeasurableEquiv

def coreShift (x : C.phase ⁻¹' C.core) : C.phase ⁻¹' C.core :=
  ⟨C.shift x, by
    change C.phase (C.shift x) ∈ C.core
    rw [C.intertwines, C.rotation_mem_core_iff]
    exact x.property⟩

def coreRotation (y : C.core) : C.core :=
  ⟨C.rotation y, (C.rotation_mem_core_iff y).mpr y.property⟩

omit [Countable A] in
@[simp] theorem core_conjugates (x : C.phase ⁻¹' C.core) :
    C.coreEquiv (C.coreShift x) = C.coreRotation (C.coreEquiv x) :=
  Subtype.ext (C.intertwines _)

variable (x₀ : X)

theorem measurable_decode : Measurable (C.decode x₀) := by
  classical
  exact C.continuous_select.measurable.dite measurable_const C.measurableSet_core

/-- The source measure is constructed by pushing the target measure through the decoder. -/
noncomputable def lifted : Measure X := ν.map (C.decode x₀)

theorem lifted_probability [IsProbabilityMeasure ν] : IsProbabilityMeasure (C.lifted ν x₀) :=
  (Measure.isProbabilityMeasure_map_iff (C.measurable_decode x₀).aemeasurable).mpr inferInstance

theorem phase_preserving (hR : MeasurePreserving C.rotation ν ν) (h : C.NullOverlaps ν) :
    MeasurePreserving C.phase (C.lifted ν x₀) ν := by
  refine ⟨C.continuous_phase.measurable, ?_⟩
  calc
    _ = ν.map (C.phase ∘ C.decode x₀) :=
      Measure.map_map C.continuous_phase.measurable (C.measurable_decode x₀)
    _ = ν.map id := Measure.map_congr ((C.ae_core ν hR h).mono fun _ hy => C.phase_decode x₀ hy)
    _ = ν := Measure.map_id

theorem lifted_invariant (hR : MeasurePreserving C.rotation ν ν) (h : C.NullOverlaps ν) :
    MeasurePreserving C.shift (C.lifted ν x₀) (C.lifted ν x₀) := by
  refine ⟨C.continuous_shift.measurable, ?_⟩
  calc
    _ = ν.map (C.shift ∘ C.decode x₀) :=
      Measure.map_map C.continuous_shift.measurable (C.measurable_decode x₀)
    _ = ν.map (C.decode x₀ ∘ C.rotation) :=
      Measure.map_congr ((C.ae_core ν hR h).mono fun _ hy => C.shift_decode x₀ hy)
    _ = (ν.map C.rotation).map (C.decode x₀) :=
      (Measure.map_map (C.measurable_decode x₀) hR.measurable).symm
    _ = C.lifted ν x₀ := by rw [hR.map_eq]; rfl

/-- Any measure with this pushforward equals the constructed lift. -/
theorem eq_lifted_of_phase_preserving (hR : MeasurePreserving C.rotation ν ν)
    (h : C.NullOverlaps ν) {μ : Measure X} (hp : MeasurePreserving C.phase μ ν) :
    μ = C.lifted ν x₀ := by
  have hx := hp.quasiMeasurePreserving.ae (C.ae_core ν hR h)
  calc
    μ = μ.map id := Measure.map_id.symm
    _ = μ.map (C.decode x₀ ∘ C.phase) :=
      Measure.map_congr (hx.mono fun x hg => (C.decode_phase x₀ x hg).symm)
    _ = (μ.map C.phase).map (C.decode x₀) :=
      (Measure.map_map (C.measurable_decode x₀) hp.measurable).symm
    _ = C.lifted ν x₀ := by rw [hp.map_eq]; rfl

omit [Countable A] [CompactSpace X] [T2Space Y] in
/-- Invariance descends through the factor. -/
theorem rotation_preserving_map {μ : Measure X} (hμ : MeasurePreserving C.shift μ μ) :
    MeasurePreserving C.rotation (μ.map C.phase) (μ.map C.phase) := by
  refine ⟨C.rotation.continuous.measurable, ?_⟩
  calc
    _ = μ.map (C.rotation ∘ C.phase) :=
      Measure.map_map C.rotation.continuous.measurable C.continuous_phase.measurable
    _ = μ.map (C.phase ∘ C.shift) := by rw [show C.rotation ∘ C.phase = C.phase ∘ C.shift
        from funext fun x => (C.intertwines x).symm]
    _ = (μ.map C.shift).map C.phase := (Measure.map_map C.continuous_phase.measurable hμ.measurable).symm
    _ = μ.map C.phase := by rw [hμ.map_eq]

/-- Unique ergodicity of the translation gives existence and uniqueness upstairs. -/
theorem existsUnique_invariantProbability [IsProbabilityMeasure ν]
    (hR : MeasurePreserving C.rotation ν ν) (h : C.NullOverlaps ν)
    (unique_target : ∀ η : Measure Y, IsProbabilityMeasure η →
      MeasurePreserving C.rotation η η → η = ν) :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving C.shift μ μ := by
  obtain ⟨y, _⟩ := (C.ae_core ν hR h).exists
  let x₀ := (C.onto y).choose
  refine ⟨C.lifted ν x₀, ⟨C.lifted_probability ν x₀, C.lifted_invariant ν x₀ hR h⟩, ?_⟩
  rintro μ ⟨hprob, hinv⟩
  apply C.eq_lifted_of_phase_preserving ν x₀ hR h
  exact ⟨C.continuous_phase.measurable, unique_target _
    ((Measure.isProbabilityMeasure_map_iff C.continuous_phase.measurable.aemeasurable).mpr hprob)
    (C.rotation_preserving_map hinv)⟩

/-- The restricted Borel equivalence preserves the actual induced measures. -/
theorem coreEquiv_preserving (hR : MeasurePreserving C.rotation ν ν) (h : C.NullOverlaps ν)
    {μ : Measure X} (hp : MeasurePreserving C.phase μ ν) :
    MeasurePreserving C.coreEquiv
      (μ.comap (Subtype.val : (C.phase ⁻¹' C.core) → X))
      (ν.comap (Subtype.val : C.core → Y)) := by
  have hs := C.measurableSet_core
  have ht := C.continuous_phase.measurable hs
  have hy := C.ae_core ν hR h
  have hx := hp.quasiMeasurePreserving.ae hy
  have ymap := (MeasurableEmbedding.subtype_coe hs).map_comap ν
  have xmap := (MeasurableEmbedding.subtype_coe ht).map_comap μ
  rw [Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hy] at ymap
  rw [Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hx] at xmap
  refine ⟨C.coreEquiv.measurable, (MeasurableEmbedding.subtype_coe hs).map_injective ?_⟩
  rw [ymap, Measure.map_map measurable_subtype_coe C.coreEquiv.measurable]
  change Measure.map (C.phase ∘ (Subtype.val : (C.phase ⁻¹' C.core) → X)) _ = ν
  rw [← Measure.map_map hp.measurable measurable_subtype_coe, xmap, hp.map_eq]

/-- The unique invariant source probability and its isomorphism on invariant conull sets. -/
structure MeasuredRealization where
  source : Measure X
  probability : IsProbabilityMeasure source
  invariant : MeasurePreserving C.shift source source
  unique : ∀ μ : Measure X, IsProbabilityMeasure μ → MeasurePreserving C.shift μ μ → μ = source
  projects : MeasurePreserving C.phase source ν
  source_conull : ∀ᵐ x ∂source, C.phase x ∈ C.core
  target_conull : ∀ᵐ y ∂ν, y ∈ C.core
  preserves : MeasurePreserving C.coreEquiv
    (source.comap (Subtype.val : (C.phase ⁻¹' C.core) → X))
    (ν.comap (Subtype.val : C.core → Y))
  conjugates : Semiconj C.coreEquiv C.coreShift C.coreRotation

/-- Construct the whole measured system from the target probability. -/
noncomputable def realize [IsProbabilityMeasure ν] (hR : MeasurePreserving C.rotation ν ν)
    (h : C.NullOverlaps ν) (unique_target : ∀ η : Measure Y, IsProbabilityMeasure η →
      MeasurePreserving C.rotation η η → η = ν) : C.MeasuredRealization ν where
  source := C.lifted ν x₀
  probability := C.lifted_probability ν x₀
  invariant := C.lifted_invariant ν x₀ hR h
  unique μ hprob hinv := C.eq_lifted_of_phase_preserving ν x₀ hR h
    ⟨C.continuous_phase.measurable, unique_target (μ.map C.phase)
      ((Measure.isProbabilityMeasure_map_iff C.continuous_phase.measurable.aemeasurable).mpr hprob)
      (C.rotation_preserving_map hinv)⟩
  projects := C.phase_preserving ν x₀ hR h
  source_conull := (C.phase_preserving ν x₀ hR h).quasiMeasurePreserving.ae (C.ae_core ν hR h)
  target_conull := C.ae_core ν hR h
  preserves := C.coreEquiv_preserving ν hR h (C.phase_preserving ν x₀ hR h)
  conjugates := C.core_conjugates

end PhaseCoding

namespace PrefixModel

variable {X E Y A : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] (D : PrefixModel X E A)
variable [TopologicalSpace Y] [AddCommGroup Y] [IsTopologicalAddGroup Y] [T2Space Y]
variable (q : E →+ Y) (δ : Y)

@[simp] theorem lift_base : D.lift D.base = 0 := D.base_unique (D.lift_spec _)

theorem lift_iterate (x : X) (t : ℕ) :
    D.lift (D.shift^[t] x) = D.lift x + D.disp x t := by
  induction t generalizing x with
  | zero => simp [D.empty_prefix]
  | succ t ih =>
    rw [iterate_succ_apply, ih, D.lift_shift, add_assoc, D.split_prefix]

omit [CompactSpace X] [T2Space X] [NormedSpace ℝ E] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [T2Space Y] in
theorem project_prefix (hδ : ∀ x, q (D.disp x 1) = δ) (x : X) (t : ℕ) :
    q (D.disp x t) = t • δ := by
  induction t generalizing x with
  | zero => simp [D.empty_prefix]
  | succ t ih => rw [← D.split_prefix, map_add, hδ, ih, succ_nsmul, add_comm]

omit [IsTopologicalAddGroup Y] in
theorem phase_surjective (hq : Continuous q) (hδ : ∀ x, q (D.disp x 1) = δ)
    (hd : DenseRange fun n : ℕ => n • δ) : Surjective (q ∘ D.lift) := by
  have hsub : (range fun n : ℕ => n • δ) ⊆ range (q ∘ D.lift) := by
    rintro _ ⟨n, rfl⟩
    refine ⟨D.shift^[n] D.base, ?_⟩
    simp [comp_apply, D.lift_iterate, D.project_prefix q δ hδ]
  exact fun y => closure_minimal hsub (isCompact_range (hq.comp D.continuous_lift)).isClosed (hd y)

omit [T2Space Y] in
private theorem addRight_pow (y : Y) (n : ℕ) :
    ((Homeomorph.addRight δ) ^ n) y = y + n • δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Homeomorph.mul_apply, ih, succ_nsmul, ← add_assoc]
    rfl

/-- Passage from the actual prefix lift to the one-sided torus coding data.
All phases, cells, and orbit visits are constructed. -/
noncomputable def toPhaseCoding (hq : Continuous q) (hδ : ∀ x, q (D.disp x 1) = δ)
    (hd : DenseRange fun n : ℕ => n • δ) (hw : Injective D.word) : PhaseCoding X Y A ℕ where
  phase := q ∘ D.lift
  continuous_phase := hq.comp D.continuous_lift
  onto := D.phase_surjective q δ hq hδ hd
  shift := D.shift
  continuous_shift := D.continuous_shift
  rotation := Homeomorph.addRight δ
  intertwines x := by
    change q (D.lift (D.shift x)) = q (D.lift x) + δ
    rw [D.lift_shift, map_add, hδ]
  cell a := q '' D.tile a
  closed_cell a := ((D.compact_K.of_isClosed_subset (D.closed_tile a) (D.tile_subset a)).image hq).isClosed
  word := D.word
  separates := hw
  time n := n
  visits x n := by
    refine ⟨D.lift x + D.disp x n, D.lift_spec x n, ?_⟩
    rw [map_add, D.project_prefix q δ hδ, zpow_natCast, addRight_pow]
    rfl

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
variable [CompactSpace Y] [FirstCountableTopology Y] [HasOuterApproxClosed Y] [Countable A]

/-- End-to-end uniqueness for projected prefix tiles and a dense torus increment. -/
theorem uniqueInvariant_of_prefix (hq : Continuous q) (hδ : ∀ x, q (D.disp x 1) = δ)
    (hd : DenseRange fun n : ℕ => n • δ) (hw : Injective D.word)
    (ν : Measure Y) [IsProbabilityMeasure ν] [ν.IsAddHaarMeasure]
    (hnull : ∀ a b, a ≠ b → ν ((q '' D.tile a) ∩ (q '' D.tile b)) = 0) :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving D.shift μ μ := by
  let C := D.toPhaseCoding q δ hq hδ hd hw
  exact C.existsUnique_invariantProbability ν (measurePreserving_add_right ν δ) hnull
    (fun η hη hR => invariantProbability_eq_haar ν η δ hd hR)

end PrefixModel
end Price
