import Price.Strip
import Price.Match
import Price.Records

/-! # A common finite pool of possible marks and a simultaneous transfer -/
open Filter Topology MeasureTheory Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

def MarksLimit (L : LimitSystem h) (y : A → ℝ) (v : A → ℤ) (m : ℤ)
    (S : Finset (Edge A)) : Prop :=
  ∀ d, d ∈ S ↔ |layerZ d.1| ≤ m ∧ y ∈ markSet L.f (L.K d.2) (d.1+v)

structure Bounds (L : LimitSystem h) (R B : ℝ) : Prop where
  base : ∀ i, ∀ x ∈ L.K i, ‖x‖ ≤ R
  cut : ∀ r i, ∀ x ∈ h.band (L.cut r) i, ‖x‖ ≤ R
  phase : 0 ≤ B

theorem LimitSystem.fnorm (L : LimitSystem h) : ‖L.f‖ ≤ 1 :=
  le_of_tendsto' L.frequency.norm (fun _ => h.freq_norm _)

omit [TopologicalSpace A] [DiscreteTopology A] [DecidableEq A] in
theorem offset_bound {f y : A → ℝ} {R B : ℝ} {v z : A → ℤ}
    (hy : ‖y‖ ≤ B) (hv : ‖piVec f v‖ ≤ 2) (hm : ‖piVec f (z+v) + y‖ ≤ R) :
    ‖piVec f z‖ ≤ R+B+2 := by
  rw [piVec_add] at hm
  apply le_trans _ (add_le_add (add_le_add hm hy) hv)
  calc
    _ = ‖(piVec f z + piVec f v + y) - y - piVec f v‖ := by simp
    _ ≤ _ := (norm_sub_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)

variable {L : LimitSystem h} {B R : ℝ}

theorem Bounds.limit_bound (hb : Bounds L R B) {y : A → ℝ} {v : A → ℤ}
    (hy : ‖y‖ ≤ B) (hv : ‖piVec L.f v‖ ≤ 2) (d : Edge A)
    (hd : y ∈ markSet L.f (L.K d.2) (d.1+v)) :
    ‖piVec L.f d.1‖ ≤ R+B+2 := offset_bound hy hv (hb.base _ _ hd)

theorem Bounds.cut_bound (hb : Bounds L R B) {y : A → ℝ} {v : A → ℤ} {r : ℕ}
    (hy : ‖y‖ ≤ B) (hv : ‖piVec (h.freq (L.cut r)) v‖ ≤ 2) (d : Edge A)
    (hd : y ∈ markEvent h (L.cut r) (shiftEdge v d)) :
    ‖piVec (h.freq (L.cut r)) d.1‖ ≤ R+B+2 := offset_bound hy hv (hb.cut _ _ _ hd)

theorem Bounds.samples (hb : Bounds L R B) {J : Type*} [Fintype J] (v : J → A → ℤ)
    (hv : ∀ i, ‖piVec L.f (v i)‖ ≤ 1) (m : ℤ) (D : Set (A → ℝ))
    (hD : MeasurableSet D) (hp : 0 < volume D) (hf : volume D ≠ ⊤)
    (hB : ∀ y ∈ D, ‖y‖ ≤ B) :
    ∃ y ∈ D, ∃ S : J → Finset (Edge A), (∀ i, MarksLimit L y (v i) m (S i)) ∧
    ∀ δ : ℝ, 0 < δ → ∃ β : ℝ, 0 < β ∧ ∀ᶠ r in atTop, ∃ E : Set (A → ℝ),
      IsCompact E ∧ β ≤ volume.real E ∧ (∀ x ∈ E, ∀ z ∈ E, ‖x-z‖ < δ) ∧
      ∀ x ∈ E, ‖x‖ ≤ B ∧ x ∈ regularPhases h (L.cut r) ∧
        ∀ i, ‖piVec (h.freq (L.cut r)) (v i)‖ ≤ 2 ∧
          Realizes h (L.cut r) x (v i) m (S i) := by
  classical
  obtain ⟨U,hU⟩ := box_exists (A := A) (R+B+2) m
  let P := univ.biUnion fun i => U.image (shiftEdge (v i))
  obtain ⟨y,hy,H⟩ := L.transfer_record P D hD hp hf
    (fun r => regularPhases h (L.cut r)) (fun _ => h.regular _)
  let S (i : J) := U.filter fun d =>
    |layerZ d.1| ≤ m ∧ y ∈ markSet L.f (L.K d.2) (d.1+v i)
  have hs (i : J) : MarksLimit L y (v i) m (S i) := by
    intro d
    rw [show S i = U.filter (fun d => |layerZ d.1| ≤ m ∧
      y ∈ markSet L.f (L.K d.2) (d.1+v i)) from rfl,mem_filter]
    exact ⟨And.right,fun hd => ⟨hU L.f L.fnorm d
      (hb.limit_bound (hB y hy) ((hv i).trans one_le_two) d hd.2) hd.1,hd⟩⟩
  refine ⟨y,hy,S,hs,?_⟩
  intro δ hδ
  obtain ⟨β,hβ,hr⟩ := H δ hδ
  refine ⟨β,hβ,?_⟩
  have hv' : ∀ᶠ r in atTop, ∀ i, ‖piVec (h.freq (L.cut r)) (v i)‖ ≤ 2 := by
    apply eventually_all.mpr
    intro i
    have ht : Tendsto (fun r => piVec (h.freq (L.cut r)) (v i)) atTop (𝓝 (piVec L.f (v i))) := by
      apply tendsto_pi_nhds.mpr
      intro j
      exact tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_pi_nhds.mp L.frequency j))
    exact ht.norm.eventually_le_const ((hv i).trans_lt one_lt_two)
  filter_upwards [hr,hv'] with r he hvi
  obtain ⟨E,hc,hm,hd,hx⟩ := he
  refine ⟨E,hc,hm,hd,?_⟩
  intro x hx'
  obtain ⟨hxd,hg,hp'⟩ := hx x hx'
  refine ⟨hB x hxd,hg,fun i => ⟨hvi i,?_⟩⟩
  intro d
  have eq (hh : d ∈ U) : x ∈ markEvent h (L.cut r) (shiftEdge (v i) d) ↔
      y ∈ markSet L.f (L.K d.2) (d.1+v i) :=
    hp' _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_image_of_mem _ hh⟩)
  constructor
  · intro hmem
    obtain ⟨hu,hl,hh⟩ := mem_filter.mp hmem
    exact ⟨hl,(eq hu).mpr hh⟩
  · rintro ⟨hl,hh⟩
    have hu := hU _ (h.freq_norm _) d (hb.cut_bound (hB x hxd) (hvi i) d hh) hl
    exact (hs i d).mpr ⟨hl,(eq hu).mp hh⟩

end Price.Directive
