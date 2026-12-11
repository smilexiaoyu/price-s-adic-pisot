import Price.Chart

/-! # The projected Rauzy subtiles tile the sum-zero plane, with their lattice indices -/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A]

/-- Cutting a set by lattice boxes and translating each piece into the unit cube
preserves its total volume. -/
private theorem chart_cube_pieces (K : Set (A → ℝ)) (hK : IsCompact K) :
    ∑' v : A → ℤ, volume (unitCube A ∩ (fun x => x + castVec v) ⁻¹' K) = volume K := by
  classical
  let box (v : A → ℤ) := (fun x => x + -castVec v) ⁻¹' unitCube A
  have hbox (x : A → ℝ) (v : A → ℤ) :
      x ∈ box v ↔ ∀ a, ⌈x a⌉ = v a + 1 := by
    simp only [box, mem_preimage, unitCube, mem_pi, mem_univ, true_implies, mem_Ioc,
      Pi.add_apply, Pi.neg_apply, castVec, Int.ceil_eq_iff, Int.cast_add, Int.cast_one]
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
    (hm.preimage (measurable_add_const (-castVec v))).inter hK.isClosed.measurableSet)]
  apply tsum_congr
  intro v
  rw [← measure_preimage_add_right volume (castVec v) (box v ∩ K)]
  congr 1
  ext x
  simp [box]

private theorem pairwise_of_sum {X ι : Type*} [MeasurableSpace X] [Countable ι] {μ : Measure X}
    {F : ι → Set X} (hm : ∀ i, MeasurableSet (F i))
    (h1 : μ (⋃ i, F i) = 1) (hs : (∑' i, μ (F i)) ≤ 1)
    (i j : ι) (hne : i ≠ j) : μ (F i ∩ F j) = 0 := by
  classical
  let G (k : ι) := if k = i then ∅ else F k
  let W := ⋃ k, G k
  have hW : F i ∪ W = ⋃ k, F k := by
    ext x
    simp only [W,mem_union,mem_iUnion,G]
    have ha (k : ι) : x ∈ (if k = i then ∅ else F k) ↔ k ≠ i ∧ x ∈ F k := by by_cases h : k = i <;> simp [h]
    simp only [ha]
    constructor
    · rintro (h|⟨k,_,hk⟩)
      · exact ⟨i,h⟩
      · exact ⟨k,hk⟩
    · rintro ⟨k,hk⟩
      by_cases he : k = i
      · exact Or.inl (he ▸ hk)
      · exact Or.inr ⟨k,he,hk⟩
  have sub : F j ⊆ W := fun x hx => mem_iUnion.mpr ⟨j,by simpa [G,hne.symm]⟩
  have hw : MeasurableSet W := MeasurableSet.iUnion fun k => by
    by_cases he : k = i <;> simp [G,he,hm]
  have hle : μ (F i) + μ W ≤ 1 := by
    apply le_trans _ hs
    rw [tsum_eq_add_tsum_ite i]
    apply add_le_add le_rfl
    apply (measure_iUnion_le G).trans
    apply le_of_eq
    apply tsum_congr
    intro k
    by_cases he : k = i <;> simp [G,he]
  rw [← measure_union_add_inter _ hw,hW,h1] at hle
  have hzero := (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (show
    1 + μ (F i ∩ W) ≤ 1 + 0 from by simpa using hle)
  exact measure_mono_null (inter_subset_inter_right _ sub) (nonpos_iff_eq_zero.mp hzero)

def tileCopies {I : Type*} (K : I → Set (A → ℝ)) (x : A → ℝ) (u : I × (A → ℤ)) : Prop :=
  x + castVec u.2 ∈ K u.1

theorem copies_unique {I : Type*} [Fintype I] (K : I → Set (A → ℝ)) (hc : ∀ i, IsCompact (K i))
    (hcover : ∀ x, ∃ u, tileCopies K x u) (hsum : ∑ i, volume (K i) ≤ 1) :
    ∀ᵐ x ∂volume, ∃! u, tileCopies K x u := by
  classical
  let F (u : I × (A → ℤ)) := unitCube A ∩ (fun x => x + castVec u.2) ⁻¹' K u.1
  have hm : MeasurableSet (unitCube A) :=
    MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ioc
  have hme (u) : MeasurableSet (F u) :=
    hm.inter ((hc u.1).isClosed.measurableSet.preimage (measurable_add_const _))
  have hu : (⋃ u, F u) = unitCube A := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    obtain ⟨u,hu⟩ := hcover x
    exact mem_iUnion.mpr ⟨u,hx,hu⟩
  have h1 : volume (⋃ u, F u) = 1 := by rw [hu]; simp [unitCube,volume_pi_pi,Real.volume_Ioc]
  have hs : (∑' u, volume (F u)) ≤ 1 := by
    rw [tsum_prod (f := fun i v => volume (F (i,v))),tsum_fintype]
    apply le_trans _ hsum
    exact le_of_eq (Finset.sum_congr rfl fun i _ => chart_cube_pieces (K i) (hc i))
  have hgood : ∀ᵐ x : A → ℝ ∂volume, ∀ (w : A → ℤ) (u v : I × (A → ℤ)),
      x + -castVec w ∈ F u → x + -castVec w ∈ F v → u = v := by
    simp only [ae_all_iff]
    intro w u v
    by_cases he : u = v
    · exact Filter.Eventually.of_forall fun _ _ _ => he
    have hn : volume ((fun x => x + -castVec w) ⁻¹' (F u ∩ F v)) = 0 := by
      rw [measure_preimage_add_right]
      exact pairwise_of_sum hme h1 hs u v he
    apply ae_iff.mpr
    exact measure_mono_null (fun x hx => by
      change ¬ (_ → _ → _) at hx
      exact ⟨by_contra fun h => hx (fun hy => (h hy).elim),by_contra fun h => hx (fun _ hy => (h hy).elim)⟩) hn
  filter_upwards [hgood] with x hx
  obtain ⟨u,hu⟩ := hcover x
  refine ⟨u,hu,?_⟩
  intro v hv
  let w (a : A) := ⌈x a⌉ - 1
  have hw : x + -castVec w ∈ unitCube A := by
    intro a _
    change x a + -(↑(⌈x a⌉ - 1 : ℤ) : ℝ) ∈ Ioc (0:ℝ) (0+1)
    rw [Int.cast_sub,Int.cast_one]
    exact ⟨by linarith [Int.ceil_lt_add_one (x a)],by linarith [Int.le_ceil (x a)]⟩
  have H (t : I × (A → ℤ)) (ht : tileCopies K x t) :
      x + -castVec w ∈ F (t.1,t.2+w) := by
    refine ⟨hw,?_⟩
    change x + -castVec w + castVec (t.2+w) ∈ K t.1
    have hg : castVec (t.2+w) = castVec t.2 + castVec w := by ext i; simp [castVec]
    rw [hg,show x + -castVec w + (castVec t.2 + castVec w) = x + castVec t.2 by abel]
    exact ht
  have hh := hx w _ _ (H v hv) (H u hu)
  simp only [Prod.mk.injEq,add_left_inj] at hh
  exact Prod.ext hh.1 hh.2

variable [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ}

/-- Dropping coordinate p identifies the sum-zero plane with real coordinates
indexed by the remaining letters, and its integral lattice with the corresponding
integer lattice. Every point is covered, and almost every point has exactly
one pair of indices (letter and lattice translate). -/
def LatticeTiling {I : Type*} (K : I → Set (A → ℝ)) : Prop :=
  (∀ x, ∃ u, tileCopies K x u) ∧ (∀ᵐ x ∂volume, ∃! u, tileCopies K x u)

theorem PRIC.rauzy_tiling (h : PRIC σ a b) (p : A) : LatticeTiling (h.flat p) := by
  have hc : ∀ x, ∃ u, tileCopies (h.flat p) x u := h.flat_cover p
  refine ⟨hc,copies_unique _ (h.flat_compact p) hc ?_⟩
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.flat_le_band p i))
  have hv : ENNReal.ofReal h.degree = 1 := by rw [h.degree_eq_one,ENNReal.ofReal_one]
  rw [PRIC.degree,ENNReal.ofReal_sum_of_nonneg (fun i _ => measureReal_nonneg)] at hv
  simp only [measureReal_def,ENNReal.ofReal_toReal (h.band_compact _ _).measure_lt_top.ne] at hv
  exact hv.le

end Price.Directive
