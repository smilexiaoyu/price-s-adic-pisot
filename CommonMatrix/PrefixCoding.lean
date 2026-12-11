import CommonMatrix.FrequencyData
import CommonMatrix.SymbolicOrigin

/-! The actual prefix lift and both symbolic torus codings for every directive,
specializing the lift and coding arguments from frozen PRICE. -/

open Matrix Filter Topology List Set Function MeasureTheory
open scoped ENNReal
open Price Price.Directive
noncomputable section
namespace CommonMatrix
variable {A I : Type*} [Fintype A] [DecidableEq A] {F : Family A I} {w : ℕ → I} {s : ℕ}

theorem FrequencyData.compact_trace (h : FrequencyData F) (x : space (F.directive w) s) :
    IsCompact (closure (range (disp h.freq x))) := by
  let D := h.bound
  have hd := h.discrepancy w s
  apply (isCompact_Icc (a := fun _ : A => -D) (b := fun _ => D)).of_isClosed_subset
    isClosed_closure
  apply closure_minimal _ isClosed_Icc
  apply range_subset_iff.mpr
  intro t
  exact ⟨fun i => (abs_le.mp (hd _ (x.property 0 t) i)).1,
    fun i => (abs_le.mp (hd _ (x.property 0 t) i)).2⟩

theorem FrequencyData.compact_tile (h : FrequencyData F) (x : space (F.directive w) s) (i : A) :
    IsCompact (tile h.freq x i) :=
  (h.compact_trace x).of_isClosed_subset isClosed_closure (tile_subset _ _ i)

theorem FrequencyData.zero_sum (h : FrequencyData F) (u : List A) :
    ∑ i, project h.freq u i = 0 := by
  have hc : ∑ i, num i u = (u.length : ℝ) := by
    unfold num; exact_mod_cast sum_counts u
  simp only [project, Finset.sum_sub_distrib, hc, ← Finset.mul_sum,
    h.normalized, mul_one, sub_self]

theorem FrequencyData.prism_compact (h : FrequencyData F) (x : space (F.directive w) s) (i : A) :
    IsCompact (prism h.freq (tile h.freq x i)) := by
  let K := tile h.freq x i
  let F := fun z : (A → ℝ) × ℝ => z.1 + z.2 • h.freq
  have hc : Continuous F := continuous_fst.add (continuous_snd.smul continuous_const)
  have he : prism h.freq K = F '' (K ×ˢ Icc 0 1) := by
    ext u
    constructor
    · rintro ⟨v, hv, t, ht, rfl⟩
      exact ⟨(v,t), ⟨hv,ht⟩, rfl⟩
    · rintro ⟨⟨v,t⟩, ⟨hv, ht⟩, rfl⟩
      exact ⟨v, hv, t, ht, rfl⟩
  rw [he]
  exact ((h.compact_tile x i).prod isCompact_Icc).image hc

theorem FrequencyData.tile_zero_sum (h : FrequencyData F) (x : space (F.directive w) s) (i : A)
    {v : A → ℝ} (hv : v ∈ tile h.freq x i) : ∑ a, v a = 0 := by
  have hc : IsClosed {z : A → ℝ | ∑ a, z a = 0} :=
    isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const
  apply (closure_minimal (t := {z : A → ℝ | ∑ a, z a = 0}) _ hc :
    tile h.freq x i ⊆ _) hv
  rintro _ ⟨k, _, rfl⟩
  exact h.zero_sum (window x.val 0 k)

theorem FrequencyData.cell_below_prism (h : FrequencyData F) (x : space (F.directive w) s) (p i : A) :
    haar (Coord p) (cell p h.freq x i) ≤
      volume (prism h.freq (tile h.freq x i)) := by
  let f := h.freq
  let K := prism f (tile f x i)
  let T := shear p f
  have hf : ∑ a, f a = 1 := h.normalized
  have hs : dropCoord p ⁻¹' cell p f x i ⊆ torusMap '' (T.toLin' '' K) := by
    rintro y ⟨v,hv,hy⟩
    let b := (AddCircle.equivIco 1 0) (y p - (v p : UnitAddCircle))
    let t := b.val
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨b.property.1,by simpa using b.property.2.le⟩
    have hq : (t : UnitAddCircle) = y p - (v p : UnitAddCircle) := AddCircle.coe_equivIco
    refine ⟨_,⟨v + t • f,⟨v,hv,t,ht,rfl⟩,rfl⟩,?_⟩
    change torusMap ((shear p f) *ᵥ (v + t • f)) = y
    rw [shear_prism p f v t hf (h.tile_zero_sum x i hv)]
    funext a
    change ((v a + t * vertical p a : ℝ) : UnitAddCircle) = y a
    by_cases he : a = p
    · subst a
      rw [vertical,ite_eq_left rfl,mul_one,AddCircle.coe_add,hq,add_sub_cancel]
    · rw [vertical,ite_eq_right he,mul_zero,add_zero]
      exact congrFun hy ⟨a,he⟩
  have hc : MeasurableSet (cell p h.freq x i) :=
    ((h.compact_tile x i).image (continuous_quotient p)).isClosed.measurableSet
  have hh : IsCompact (T.toLin' '' K) :=
    (h.prism_compact x i).image T.toLin'.continuous_of_finiteDimensional
  rw [← (preserving_drop p).measure_preimage hc.nullMeasurableSet]
  apply (measure_mono hs).trans
  apply (haar_image_le hh).trans
  rw [Measure.addHaar_image_linearMap,LinearMap.det_toLin',show T.det = 1 from det_shear _ _ hf,
    abs_one, ENNReal.ofReal_one,one_mul]

variable [TopologicalSpace A] [DiscreteTopology A]

def FrequencyData.origin (h : FrequencyData F) (w : ℕ → I) (s : ℕ) : space (F.directive w) s :=
  (h.family.aligned w s).choose

theorem FrequencyData.origin_spec (h : FrequencyData F) (w : ℕ → I) (s : ℕ) :
    Aligned (h.origin w s) := (h.family.aligned w s).choose_spec

def FrequencyData.prefixModel (h : FrequencyData F) (x : space (F.directive w) s) :
    PrefixModel (space (F.directive w) s) (A → ℝ) A where
  shift := shift (F.directive w) s
  continuous_shift := (shift (F.directive w) s).continuous
  base := x
  minimal := h.family.minimal w s
  word y t := y.val (t : ℤ)
  open_cylinder t a := (isOpen_discrete {a}).preimage
    ((continuous_apply (t : ℤ)).comp (continuous_subtype_val :
      Continuous (fun y : space (F.directive w) s => y.val)))
  shift_word y t := by change y.val ((t : ℤ) + 1) = _; simp
  disp := disp h.freq
  continuous_disp := continuous_disp _
  empty_prefix := empty_disp _
  split_prefix := split_disp _
  K := closure (range (disp h.freq x))
  compact_K := h.compact_trace x
  prefix_dense := Set.Subset.rfl
  tile := tile h.freq x
  closed_tile _ := isClosed_closure
  tile_subset := tile_subset _ _
  base_prefix := prefix_mem _ _

def FrequencyData.phase (h : FrequencyData F) (x : space (F.directive w) s) (p : A) :
    space (F.directive w) s → UnitAddTorus (Coord p) := quotient p ∘ (h.prefixModel x).lift

theorem FrequencyData.continuous_phase (h : FrequencyData F) (x : space (F.directive w) s) (p : A) :
    Continuous (h.phase x p) :=
  (continuous_quotient p).comp (h.prefixModel x).continuous_lift

theorem FrequencyData.phase_step (h : FrequencyData F) (x : space (F.directive w) s) (p : A) (y : space (F.directive w) s) :
    h.phase x p (translate 1 y) = h.phase x p y + vector p h.freq := by
  let D := h.prefixModel x
  change quotient p (D.lift (D.shift y)) = quotient p (D.lift y) + _
  rw [D.lift_shift, map_add]
  exact congrArg (_ + ·) (quotient_one p h.freq y)

theorem FrequencyData.phase_orbit (h : FrequencyData F) (x : space (F.directive w) s) (p : A) (y : space (F.directive w) s)
    (i : ℤ) :
    ((Homeomorph.addRight (vector p h.freq)) ^ i) (h.phase x p y) =
      h.phase x p (translate i y) := by
  let R := Homeomorph.addRight (vector p h.freq)
  have step (v : space (F.directive w) s) : h.phase x p (translate 1 v) = R (h.phase x p v) :=
    h.phase_step x p v
  change (R ^ i) (h.phase x p y) = _
  induction i using Int.induction_on generalizing y with
  | zero => simp
  | succ i ih =>
    rw [_root_.zpow_add_one, Homeomorph.mul_apply, ← step, ih, translate_add]
  | pred i ih =>
    have rev : R⁻¹ (h.phase x p y) = h.phase x p (translate (-1) y) := by
      apply R.injective
      rw [← step, ← translate_add, add_neg_cancel, translate_zero]
      exact R.apply_symm_apply _
    rw [_root_.zpow_sub_one, Homeomorph.mul_apply, rev, ih, sub_eq_add_neg, translate_add]

theorem FrequencyData.visit (h : FrequencyData F) (x : space (F.directive w) s) (p : A) (y : space (F.directive w) s) (i : ℤ) :
    ((Homeomorph.addRight (vector p h.freq)) ^ i) (h.phase x p y) ∈
      cell p h.freq x (y.val i) := by
  rw [h.phase_orbit]
  let D := h.prefixModel x
  refine ⟨D.lift (translate i y), ?_, rfl⟩
  have hm := D.lift_spec (translate i y) 0
  rw [D.empty_prefix, add_zero] at hm
  change _ ∈ tile h.freq x (y.val (((0 : ℕ) : ℤ) + i)) at hm
  simpa only [Nat.cast_zero, zero_add] using hm

def FrequencyData.coding (h : FrequencyData F) (x : space (F.directive w) s) (p : A)
    (hd : DenseRange fun m : ℕ => m • vector p h.freq) :
    PhaseCoding (space (F.directive w) s) (UnitAddTorus (Coord p)) A ℤ where
  phase := h.phase x p
  continuous_phase := h.continuous_phase x p
  onto := (h.prefixModel x).phase_surjective (quotient p) (vector p h.freq)
    (continuous_quotient p) (quotient_one p h.freq) hd
  shift := shift (F.directive w) s
  continuous_shift := (shift (F.directive w) s).continuous
  rotation := Homeomorph.addRight (vector p h.freq)
  intertwines := h.phase_step x p
  cell := cell p h.freq x
  closed_cell i := ((h.compact_tile x i).image (continuous_quotient p)).isClosed
  word y := y.val
  separates := Subtype.val_injective
  time := id
  visits := h.visit x p

theorem FrequencyData.phase_onto (h : FrequencyData F) (x : space (F.directive w) s) (p : A) :
    Function.Surjective (h.phase x p) :=
  (h.coding x p (h.dense_rotation p)).onto

theorem FrequencyData.cell_cover (h : FrequencyData F) (x : space (F.directive w) s) (p : A) :
    ⋃ a, cell p h.freq x a = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨z,rfl⟩ := h.phase_onto x p y
  exact mem_iUnion.mpr ⟨z.val 0, by simpa using h.visit x p z 0⟩

theorem FrequencyData.one_le_mass (h : FrequencyData F) (x : space (F.directive w) s) (p : A) :
    1 ≤ cellMass h.freq x p := by
  have hh := measure_iUnion_fintype_le (haar (Coord p)) (cell p h.freq x)
  rwa [h.cell_cover x p,measure_univ] at hh

theorem FrequencyData.mass_iff (h : FrequencyData F) (x : space (F.directive w) s) (p : A) :
    cellMass h.freq x p ≤ 1 ↔ Separated h.freq x p := by
  have hm (a : A) : MeasurableSet (cell p h.freq x a) :=
    (((h.compact_tile x a).image (continuous_quotient p)).isClosed).measurableSet
  constructor
  · intro hh i j hij
    have hb := (union_overlap_bound (haar (Coord p)) _ hm (h.cell_cover x p) hij).trans hh
    rw [← nonpos_iff_eq_zero, ← ENNReal.add_le_add_iff_left ENNReal.one_ne_top, add_zero]
    exact hb
  · intro hh
    have hd : Pairwise (Function.onFun (AEDisjoint (haar (Coord p))) (cell p h.freq x)) :=
      fun i j hij => hh i j hij
    have he := measure_iUnion₀ hd (fun a => (hm a).nullMeasurableSet)
    rw [h.cell_cover x p,measure_univ,tsum_fintype] at he
    exact he.ge

theorem FrequencyData.phase_eq_of_future_eq (h : FrequencyData F) (p : A) {x y : space (F.directive w) 0}
    (he : future x = future y) : h.phase (h.origin w 0) p x = h.phase (h.origin w 0) p y := by
  let D := h.prefixModel (h.origin w 0)
  have hw (i : ℕ) : x.val (i : ℤ) = y.val (i : ℤ) :=
    congrArg (fun z : oneSpace (F.directive w) => z.val i) he
  have hd (m : ℕ) : disp h.freq x m = disp h.freq y m := by
    apply congrArg (project h.freq)
    apply congrArg List.ofFn
    funext i
    simpa only [zero_add] using hw i.val
  apply congrArg (quotient p)
  change D.lift x = D.lift y
  apply D.unique_lift _ (D.lift_spec y)
  intro t
  change D.lift x + disp h.freq y t ∈ tile h.freq (h.origin w 0) (y.val (t : ℤ))
  rw [← hd t, ← hw t]
  exact D.lift_spec x t

/-- The common torus phase of all two-sided extensions. -/
def FrequencyData.onePhase (h : FrequencyData F) (p : A) (x : oneSpace (F.directive w)) : UnitAddTorus (Coord p) :=
  h.phase (h.origin w 0) p (h.family.future_surjective w x).choose

@[simp] theorem FrequencyData.onePhase_future (h : FrequencyData F) (p : A) (x : space (F.directive w) 0) :
    h.onePhase (w := w) p (future x) = h.phase (h.origin w 0) p x :=
  h.phase_eq_of_future_eq p (h.family.future_surjective w (future x)).choose_spec

theorem FrequencyData.continuous_onePhase (h : FrequencyData F) (p : A) : Continuous (h.onePhase (w := w) p) := by
  have hq := (continuous_future (F.directive w)).isClosedMap.isQuotientMap (continuous_future (F.directive w))
    (h.family.future_surjective w)
  apply hq.continuous_iff.mpr
  rw [show h.onePhase (w := w) p ∘ future = h.phase (h.origin w 0) p from funext (h.onePhase_future p)]
  exact h.continuous_phase (h.origin w 0) p

/-- The one-sided coding uses the level-zero tiles and the original torus translation. -/
def FrequencyData.oneCoding (h : FrequencyData F) (p : A) :
    PhaseCoding (oneSpace (F.directive w)) (UnitAddTorus (Coord p)) A ℕ where
  phase := h.onePhase (w := w) p
  continuous_phase := h.continuous_onePhase p
  onto z := by
    obtain ⟨x, hx⟩ := h.phase_onto (h.origin w 0) p z
    exact ⟨future x, (h.onePhase_future p x).trans hx⟩
  shift := oneShift (F.directive w)
  continuous_shift := continuous_oneShift (F.directive w)
  rotation := Homeomorph.addRight (vector p h.freq)
  intertwines x := by
    obtain ⟨y, rfl⟩ := h.family.future_surjective w x
    rw [← future_shift, h.onePhase_future, h.onePhase_future]
    exact h.phase_step (h.origin w 0) p y
  cell := cell p h.freq (h.origin w 0)
  closed_cell i := ((h.compact_tile (h.origin w 0) i).image (continuous_quotient p)).isClosed
  word x := x.val
  separates := Subtype.val_injective
  time i := (i : ℤ)
  visits x i := by
    obtain ⟨y, rfl⟩ := h.family.future_surjective w x
    rw [h.onePhase_future]
    exact h.visit (h.origin w 0) p y i


variable [MeasurableSpace A] [BorelSpace A]

theorem FrequencyData.spectrum_of_mass (h : FrequencyData F) (w : ℕ → I) (p : A)
    (hm : cellMass h.freq (h.origin w 0) p ≤ 1) :
    PureSystem (shift (F.directive w) 0) ∧ PureSystem (oneShift (F.directive w)) := by
  have hsep := (h.mass_iff (h.origin w 0) p).mp hm
  exact ⟨((h.coding (h.origin w 0) p (h.dense_rotation p)).torus_realization
    (vector p h.freq) rfl (h.dense_rotation p) hsep).2,
    ((h.oneCoding (w := w) p).torus_realization (vector p h.freq) rfl
      (h.dense_rotation p) hsep).2⟩

omit [MeasurableSpace A] [BorelSpace A] in
theorem FrequencyData.cellMass_le_of_prism_bounds (h : FrequencyData F) (w : ℕ → I) (p : A)
    (hb : ∀ i, volume.real (prism h.freq (tile h.freq (h.origin w 0) i)) ≤ h.freq i) :
    cellMass h.freq (h.origin w 0) p ≤ 1 := by
  calc
    _ ≤ ∑ i, ENNReal.ofReal (h.freq i) := by
      apply Finset.sum_le_sum
      intro i _
      apply (h.cell_below_prism (h.origin w 0) p i).trans
      rw [← ENNReal.ofReal_toReal (h.prism_compact (h.origin w 0) i).measure_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (hb i)
    _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (h.positive i).le),
      h.normalized, ENNReal.ofReal_one]

theorem FrequencyData.spectrum_of_prism_bounds (h : FrequencyData F) (w : ℕ → I)
    (hb : ∀ i, volume.real (prism h.freq (tile h.freq (h.origin w 0) i)) ≤ h.freq i) :
    PureSystem (shift (F.directive w) 0) ∧ PureSystem (oneShift (F.directive w)) := by
  obtain ⟨p⟩ := h.family.alphabet
  exact h.spectrum_of_mass w p (h.cellMass_le_of_prism_bounds w p hb)

end CommonMatrix
