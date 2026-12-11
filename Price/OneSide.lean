import Price.Conclusion

/-! # One-sided language shift and its torus realization -/

open Filter Topology Set Function MeasureTheory
noncomputable section
namespace Price.Directive

variable {A : Type*} {σ : Seq A} {n l : ℕ → ℕ}

/-- The word of length `m` beginning at position `k` of a right-infinite sequence. -/
def oneWindow (x : ℕ → A) (k m : ℕ) : List A :=
  List.ofFn fun i : Fin m => x (k + i.val)

/-- The one-sided subshift of the level-zero language. -/
def oneSpace (σ : Seq A) : Set (ℕ → A) :=
  {x | ∀ k m, oneWindow x k m ∈ language σ 0}

def oneShift (σ : Seq A) (x : oneSpace σ) : oneSpace σ :=
  ⟨fun i => x.val (i + 1), fun k m => by
    simpa only [oneWindow, Nat.add_right_comm k 1] using x.property (k + 1) m⟩

/-- Restriction of a two-sided orbit to its nonnegative coordinates. -/
def future (x : space σ 0) : oneSpace σ :=
  ⟨fun i => x.val (i : ℤ), fun k m => by
    simpa only [oneWindow, window, Nat.cast_add] using x.property (k : ℤ) m⟩

theorem future_shift (x : space σ 0) : future (translate 1 x) = oneShift σ (future x) := by
  apply Subtype.ext
  funext i
  simp [oneShift, future]

variable [TopologicalSpace A]

theorem continuous_future (σ : Seq A) : Continuous (future (σ := σ)) := by
  unfold future
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply (i : ℤ)).comp
    (continuous_subtype_val : Continuous (fun x : space σ 0 => x.val))

theorem continuous_oneShift (σ : Seq A) : Continuous (oneShift σ) := by
  unfold oneShift
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply (i + 1)).comp
    (continuous_subtype_val : Continuous (fun x : oneSpace σ => x.val))

variable [DiscreteTopology A]

theorem closed_oneSpace (σ : Seq A) : IsClosed (oneSpace σ) := by
  let cut (k m : ℕ) (x : ℕ → A) := fun i : Fin m => x (k + i.val)
  have hc (k m : ℕ) : Continuous (cut k m) := continuous_pi fun _ => continuous_apply _
  have he : oneSpace σ = ⋂ k : ℕ, ⋂ m : ℕ, cut k m ⁻¹' {w | List.ofFn w ∈ language σ 0} := by
    ext x
    simp [oneSpace, oneWindow, cut]
  rw [he]
  exact isClosed_iInter fun k => isClosed_iInter fun m => (isClosed_discrete _).preimage (hc k m)

instance [Fintype A] (σ : Seq A) : CompactSpace (oneSpace σ) :=
  isCompact_iff_compactSpace.mp (closed_oneSpace σ).isCompact

variable [Fintype A] [DecidableEq A]

/-- Every legal right-infinite sequence extends to a two-sided one. -/
theorem PRIC.future_surjective (h : PRIC σ n l) : Surjective (future (σ := σ)) := by
  intro x
  choose y hy using fun m : ℕ => h.starts 0 (x.property 0 m)
  have ht : Tendsto (fun m => future (y m)) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop i] with m hm
    have hi : i < (oneWindow x.val 0 m).length := by simpa [oneWindow] using hm
    simpa [future, oneWindow, hm] using (hy m i hi).symm
  exact (isCompact_range (continuous_future σ)).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun m => mem_range_self (y m))

/-- The prefix lift only uses the future letters and their prefix displacements. -/
theorem PRIC.phase_eq_of_future_eq (h : PRIC σ n l) (p : A) {x y : space σ 0}
    (he : future x = future y) : h.phase (h.origin 0) p x = h.phase (h.origin 0) p y := by
  let D := h.prefixModel (h.origin 0)
  have hw (i : ℕ) : x.val (i : ℤ) = y.val (i : ℤ) :=
    congrArg (fun z : oneSpace σ => z.val i) he
  have hd (m : ℕ) : disp (h.freq 0) x m = disp (h.freq 0) y m := by
    apply congrArg (project (h.freq 0))
    apply congrArg List.ofFn
    funext i
    simpa only [zero_add] using hw i.val
  apply congrArg (quotient p)
  change D.lift x = D.lift y
  apply D.unique_lift _ (D.lift_spec y)
  intro t
  change D.lift x + disp (h.freq 0) y t ∈ tile (h.freq 0) (h.origin 0) (y.val (t : ℤ))
  rw [← hd t, ← hw t]
  exact D.lift_spec x t

/-- The common torus phase of all two-sided extensions. -/
def PRIC.onePhase (h : PRIC σ n l) (p : A) (x : oneSpace σ) : UnitAddTorus (Coord p) :=
  h.phase (h.origin 0) p (h.future_surjective x).choose

@[simp] theorem PRIC.onePhase_future (h : PRIC σ n l) (p : A) (x : space σ 0) :
    h.onePhase p (future x) = h.phase (h.origin 0) p x :=
  h.phase_eq_of_future_eq p (h.future_surjective (future x)).choose_spec

theorem PRIC.continuous_onePhase (h : PRIC σ n l) (p : A) : Continuous (h.onePhase p) := by
  have hq := (continuous_future σ).isClosedMap.isQuotientMap (continuous_future σ)
    h.future_surjective
  apply hq.continuous_iff.mpr
  rw [show h.onePhase p ∘ future = h.phase (h.origin 0) p from funext (h.onePhase_future p)]
  exact h.continuous_phase (h.origin 0) p

/-- The one-sided coding uses the level-zero tiles and the original torus translation. -/
def PRIC.oneCoding (h : PRIC σ n l) (p : A) :
    PhaseCoding (oneSpace σ) (UnitAddTorus (Coord p)) A ℕ where
  phase := h.onePhase p
  continuous_phase := h.continuous_onePhase p
  onto z := by
    obtain ⟨x, hx⟩ := h.phase_onto (h.origin 0) p z
    exact ⟨future x, (h.onePhase_future p x).trans hx⟩
  shift := oneShift σ
  continuous_shift := continuous_oneShift σ
  rotation := Homeomorph.addRight (vector p (h.freq 0))
  intertwines x := by
    obtain ⟨y, rfl⟩ := h.future_surjective x
    rw [← future_shift, h.onePhase_future, h.onePhase_future]
    exact h.phase_step (h.origin 0) p y
  cell := cell p (h.freq 0) (h.origin 0)
  closed_cell i := ((h.compact_tile (h.origin 0) i).image (continuous_quotient p)).isClosed
  word x := x.val
  separates := Subtype.val_injective
  time i := (i : ℤ)
  visits x i := by
    obtain ⟨y, rfl⟩ := h.future_surjective x
    rw [h.onePhase_future]
    exact h.visit (h.origin 0) p y i

variable [MeasurableSpace A] [BorelSpace A]

/-- The one-sided language shift has a measured torus realization, a unique invariant
probability, and pure discrete spectrum. -/
theorem PRIC.one_sided (h : PRIC σ n l) (p : A) :
    Nonempty ((h.oneCoding p).MeasuredRealization (haar (Coord p))) ∧ PureSystem (oneShift σ) := by
  apply (h.oneCoding p).torus_realization (vector p (h.freq 0)) rfl (h.dense_rotation 0 p)
  apply (h.mass_iff (h.origin 0) p).mp
  simpa only [h.degree_eq_one, ENNReal.ofReal_one] using h.mass_below_degree p

end Price.Directive
