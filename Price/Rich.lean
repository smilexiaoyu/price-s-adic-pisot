import Price.Frame

open Filter Topology Set MeasureTheory
noncomputable section

namespace Price.Directive

/-- Round points on the frequency line, spaced so their chosen coordinate is integral. -/
private theorem bounded_marks {A : Type*} [Fintype A] (f : A → ℝ) (hf : GenericFreq f)
    (i : A) : ∃ (z : ℕ → A → ℤ) (C : ℝ),
      Function.Injective z ∧ ∀ k, ‖piVec f (z k)‖ ≤ C := by
  classical
  let t (k : ℕ) : ℝ := k / f i
  let z (k : ℕ) (j : A) : ℤ := ⌊t k * f j⌋
  have hi (k : ℕ) : z k i = k := by
    simp [z, t, (hf.1 i).ne']
  have hinj : Function.Injective z := by
    intro k l he
    exact_mod_cast (hi k).symm.trans ((congrFun he i).trans (hi l))
  let err (k : ℕ) := castVec (z k) - t k • f
  have herr (k : ℕ) : err k ∈ Icc (-1 : A → ℝ) 0 := by
    constructor <;> intro j
    · change -1 ≤ (⌊t k * f j⌋ : ℤ) - t k * f j
      linarith [Int.lt_floor_add_one (t k * f j)]
    · change (⌊t k * f j⌋ : ℤ) - t k * f j ≤ 0
      exact sub_nonpos.mpr (Int.floor_le _)
  have hc : Continuous (proj f) := by
    unfold proj hor
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_Icc.image hc :
    IsCompact (proj f '' Icc (-1 : A → ℝ) 0)).isBounded.exists_norm_le
  refine ⟨z,C,hinj,fun k => ?_⟩
  have he : castVec (z k) = err k + t k • f := (sub_add_cancel ..).symm
  rw [← proj_z,he,proj_parallel _ _ hf.2.1]
  exact hC _ ⟨_,herr k,rfl⟩

/-- In a finite-measure region, a sequence of sets of uniformly positive measure
has arbitrarily large finite subfamilies with positive common intersection. -/
private theorem rich_overlap {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F : ℕ → Set X) (W : Set X) (hw : μ W ≠ ⊤) (hm : ∀ k, MeasurableSet (F k))
    (hsub : ∀ k, F k ⊆ W) {p : ENNReal} (hp : 0 < p) (hvol : ∀ k, p ≤ μ (F k))
    (n : ℕ) : ∃ (D : Set X) (T : Finset ℕ), MeasurableSet D ∧ 0 < μ D ∧ D ⊆ W ∧
      T.card = n ∧ ∀ k ∈ T, D ⊆ F k := by
  classical
  let U (k : ℕ) := ⋃ j : {j : ℕ // k ≤ j}, F j.val
  have hU (k : ℕ) : MeasurableSet (U k) := MeasurableSet.iUnion fun j => hm j.val
  have hUW (k : ℕ) : U k ⊆ W := iUnion_subset fun j => hsub j.val
  have hanti : Antitone U := by
    intro k l hkl x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨j.val,hkl.trans j.property⟩,hj⟩
  let P := ⋂ k, U k
  have hP : 0 < μ P := by
    apply hp.trans_le
    apply ge_of_tendsto (tendsto_measure_iInter_atTop (fun k => (hU k).nullMeasurableSet)
      hanti ⟨0,measure_ne_top_of_subset (hUW 0) hw⟩)
    apply Eventually.of_forall
    intro k
    exact (hvol k).trans (measure_mono (subset_iUnion (fun j : {j : ℕ // k ≤ j} => F j.val)
      ⟨k,le_rfl⟩))
  suffices ∃ (D : Set X) (T : Finset ℕ), MeasurableSet D ∧ 0 < μ D ∧ D ⊆ P ∧
      T.card = n ∧ ∀ k ∈ T, D ⊆ F k by
    obtain ⟨D,T,hD,hd,hDP,ht,hf⟩ := this
    exact ⟨D,T,hD,hd,hDP.trans ((iInter_subset U 0).trans (hUW 0)),ht,hf⟩
  induction n with
  | zero => exact ⟨P,∅,MeasurableSet.iInter hU,hP,Subset.rfl,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨D,T,hD,hd,hDP,ht,hf⟩ := ih
    let N := T.sup id + 1
    have hcover : D ⊆ ⋃ j : {j : ℕ // N ≤ j}, D ∩ F j.val := by
      intro x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp (mem_iInter.mp (hDP hx) N)
      exact mem_iUnion.mpr ⟨j,hx,hj⟩
    have hex : ∃ j : {j : ℕ // N ≤ j}, 0 < μ (D ∩ F j.val) := by
      by_contra! hn
      exact hd.ne' (measure_mono_null hcover (measure_iUnion_null fun j => nonpos_iff_eq_zero.mp (hn j)))
    obtain ⟨j,hj⟩ := hex
    have hjT : j.val ∉ T := by
      intro hin
      have hle : j.val ≤ T.sup id := Finset.le_sup (f := id) hin
      exact (Nat.not_succ_le_self _ ) (j.property.trans hle)
    refine ⟨D ∩ F j.val,insert j.val T,hD.inter (hm _),hj,inter_subset_left.trans hDP,?_,?_⟩
    · rw [Finset.card_insert_of_notMem hjT,ht]
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact inter_subset_right
      · exact inter_subset_left.trans (hf k hk)

variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

theorem LimitSystem.rich (L : LimitSystem h) (i : A) :
    ∃ B : ℝ, ∀ n : ℕ, ∃ (m : ℤ) (D : Set (A → ℝ)) (S : Finset (Edge A)),
      0 ≤ m ∧ MeasurableSet D ∧ 0 < volume D ∧ volume D ≠ ⊤ ∧ n ≤ S.card ∧
      (∀ y ∈ D, ‖y‖ ≤ B) ∧ ∀ e ∈ S, |∑ j, e.1 j| ≤ m ∧
        ∀ y ∈ D, y ∈ markSet L.f (L.K e.2) e.1 := by
  classical
  obtain ⟨z,C,hz,hC⟩ := bounded_marks L.f L.generic i
  obtain ⟨R,_,hR⟩ := L.bounded
  let W := Metric.closedBall (0 : A → ℝ) (R+C)
  let F (k : ℕ) := markSet L.f (L.K i) (z k)
  have hW : volume W ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hm (k : ℕ) : MeasurableSet (F k) :=
    (L.measurable i).preimage (measurable_const_add _)
  have hs (k : ℕ) : F k ⊆ W := by
    intro y hy
    have h₁ := hR i _ (show piVec L.f (z k) + y ∈ L.K i from hy)
    have h₂ := norm_sub_le (piVec L.f (z k) + y) (piVec L.f (z k))
    rw [add_sub_cancel_left] at h₂
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; linarith [hC k])
  have hp : 0 < volume (L.K i) := by
    have hreal : 0 < volume.real (L.K i) := by
      rw [L.mass]
      exact mul_pos (zero_lt_one.trans_le h.one_le_degree) (L.generic.1 i)
    exact (ENNReal.toReal_pos_iff.mp hreal).1
  refine ⟨R+C,fun n => ?_⟩
  obtain ⟨D,T,hD,hd,hDW,hT,hF⟩ := rich_overlap volume F W hW hm hs hp
    (fun k => (measure_preimage_add volume (piVec L.f (z k)) (L.K i)).ge) n
  let E : ℕ ↪ Edge A := ⟨fun k => (z k,i), fun _ _ he => hz (congrArg Prod.fst he)⟩
  let S := T.map E
  let size (e : Edge A) := |∑ j, e.1 j|
  refine ⟨∑ e ∈ S, size e,D,S,Finset.sum_nonneg (fun _ _ => abs_nonneg _),hD,hd,
    measure_ne_top_of_subset hDW hW,?_,?_,?_⟩
  · simp [S,hT]
  · intro y hy
    simpa only [dist_zero_right] using Metric.mem_closedBall.mp (hDW hy)
  · intro e he
    refine ⟨Finset.single_le_sum (f := size) (fun _ _ => abs_nonneg _) he,?_⟩
    obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp he
    exact hF k hk

end Price.Directive
