import Price.FixedLoss

/-! # Unique preimages of marked edges under the actual substitution -/
open Matrix Filter Topology Set MeasureTheory Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

def Hits (σ : Seq A) (m : ℕ) (d e : Edge A) : Prop :=
  (e.1 - mat σ 0 m *ᵥ d.1,e.2) ∈ edges (block σ 0 m d.2)

def markEvent (h : PRIC σ a b) (m : ℕ) (d : Edge A) :=
  markSet (h.freq m) (h.band m d.2) d.1

def shiftEdge (z : A → ℤ) (d : Edge A) : Edge A := (d.1 + z, d.2)

theorem PRIC.draw (h : PRIC σ a b) (m : ℕ) (y : A → ℝ) (e : Edge A) :
    probePoint h m e.1 y ∈ h.band 0 e.2 ↔
    ∃ d, y ∈ markEvent h m d ∧ Hits σ m d e := by
  let M := mat σ 0 m
  let T := prismMatrix (h.freq 0) (block σ 0 m)
  have H (z : A → ℤ) (p : List A) (he : M *ᵥ z + counts p = e.1) :
      probePoint h m e.1 y = project (h.freq 0) p + T *ᵥ (piVec (h.freq m) z + y) := by
    have ht : T *ᵥ piVec (h.freq m) z = piVec (h.freq 0) (M *ᵥ z) := by
      simpa only [zero_add] using h.prismMatrix_piVec 0 m z
    unfold probePoint
    rw [← he,piVec_add,piVec_counts,mulVec_add,ht]
    change _ + _ + T *ᵥ y = _
    abel
  rw [PRIC.band, h.prism_equation m _ (h.origin (0+m)) (h.origin_spec 0) (h.origin_spec _),zero_add]
  constructor
  · rintro ⟨j,p,t,w,hj,hw,he⟩
    let z := M⁻¹ *ᵥ (e.1 - counts p)
    have hz : M *ᵥ z = e.1 - counts p := by
      rw [show z = M⁻¹ *ᵥ (e.1 - counts p) from rfl,mulVec_mulVec,
        mul_nonsing_inv M (h.unit_det 0 m),one_mulVec]
    refine ⟨(z,j),?_,(mem_edges ..).mpr ⟨p,t,hj,?_⟩⟩
    · have hdet : IsUnit T.det := by
        apply isUnit_iff_ne_zero.mpr
        apply abs_pos.mp
        rw [show T = prismMatrix (h.freq 0) (block σ 0 m) from rfl,h.abs_det_prismMatrix]
        exact inv_pos.mpr (h.scale_pos _ (h.freq_spec _))
      have hi := Matrix.mulVec_injective_iff_isUnit.mpr (T.isUnit_iff_isUnit_det.mpr hdet)
      have hh : piVec (h.freq m) z + y = w :=
        hi (add_left_cancel ((H z p (eq_sub_iff_add_eq.mp hz)).symm.trans he))
      change piVec _ z + y ∈ h.band m j
      rwa [hh]
    · change counts p = e.1 - M *ᵥ z
      rw [hz,sub_sub_cancel]
  · rintro ⟨⟨z,j⟩,hy,hj⟩
    obtain ⟨p,t,hp,hh⟩ := (mem_edges ..).mp hj
    refine ⟨j,p,t,_,hp,hy,H z p ?_⟩
    change counts p = e.1 - M *ᵥ z at hh
    rw [hh,add_sub_cancel]

theorem PRIC.draw_shift (h : PRIC σ a b) (m : ℕ) (y : A → ℝ) (v : A → ℤ) (e : Edge A) :
    probePoint h m e.1 y ∈ shiftedBand h m v e.2 ↔
    ∃ d, y ∈ markEvent h m (shiftEdge v d) ∧ Hits σ m d e := by
  have he : displacement σ h m v + probePoint h m e.1 y =
      probePoint h m e.1 (piVec (h.freq m) v + y) := by
    have ht := h.prismMatrix_piVec 0 m v
    rw [zero_add] at ht
    unfold displacement probePoint
    rw [mulVec_add,ht]
    abel
  change displacement _ _ _ _ + _ ∈ h.band 0 e.2 ↔ _
  rw [he,h.draw]
  simp only [markEvent,markSet,shiftEdge,Set.mem_preimage,piVec_add,add_assoc]

def regularPhases (h : PRIC σ a b) (m : ℕ) := {y | ∀ d e : Edge A,
    y ∈ markEvent h m d → y ∈ markEvent h m e → 0 < volume (markEvent h m d ∩ markEvent h m e)}

theorem PRIC.regular (h : PRIC σ a b) (m : ℕ) :
    ∀ᵐ y ∂volume, y ∈ regularPhases h m := by
  unfold regularPhases
  simp only [Set.mem_ofPred_eq,ae_all_iff]
  intro d e
  by_cases he : 0 < volume (markEvent h m d ∩ markEvent h m e)
  · exact Eventually.of_forall fun _ _ _ => he
  have h0 : volume (markEvent h m d ∩ markEvent h m e) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt he)
  filter_upwards [ae_iff.mpr (show volume {y | ¬y ∉ markEvent h m d ∩ markEvent h m e} = 0 by simpa using h0)]
    with y hy
  exact fun hd he => (hy ⟨hd,he⟩).elim

set_option maxHeartbeats 800000 in
theorem PRIC.unique_draw (h : PRIC σ a b) (m : ℕ) {y : A → ℝ} (hy : y ∈ regularPhases h m)
    (v : A → ℤ) (e d c : Edge A) (hd : y ∈ markEvent h m (shiftEdge v d)) (hd' : Hits σ m d e)
    (hc : y ∈ markEvent h m (shiftEdge v c)) (hc' : Hits σ m c e) : d = c := by
  obtain ⟨p,t,hp,he⟩ := (mem_edges ..).mp hd'
  obtain ⟨q,u,hq,hf⟩ := (mem_edges ..).mp hc'
  by_contra hn
  have hne : d.1 + v ≠ c.1 + v ∨ d.2 ≠ c.2 := by
    by_contra! ha
    exact hn (Prod.ext (add_right_cancel ha.1) ha.2)
  have hj := h.no_coincident_child 0 m (d.1 + v) (c.1 + v) e.2 d.2 c.2 p q t u hp hq hne
  rw [zero_add] at hj
  apply hj (hy (shiftEdge v d) (shiftEdge v c) hd hc)
  have aux (a b x : A → ℤ) : a + b + (x-a) = b+x := by abel
  rw [mulVec_add,mulVec_add,he,hf,aux,aux]

end Price.Directive
