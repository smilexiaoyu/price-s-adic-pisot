import Price.Slanted
import Price.Packing

/-! # A second crossing from the lattice packing inequality

Tilt and shorten the prisms in a single distinguished height direction.
A volume excess survives the shortening. The open overlap of the two height
intervals will be independent of the cut. No ergodic theorem for flows is needed.
-/
open Matrix Filter Topology Set MeasureTheory
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ} {h : PRIC σ n l}

/-- If the projected point lies on a tile, any representative in the
unit layer belongs to its prism. -/
theorem PRIC.in_band (h : PRIC σ n l) (s : ℕ) (i : A) (x : A → ℝ)
    (hx : proj (h.freq s) x ∈ tile (h.freq s) (h.origin s) i)
    (ht : hor x ∈ Icc (0:ℝ) 1) : x ∈ h.band s i :=
  ⟨_,hx,_,ht,(sub_add_cancel x _).symm⟩

theorem PRIC.joint_slab (h : PRIC σ n l) (s : ℕ) {g : A → ℝ} (hg : ∀ a, 0 < g a)
    {c : ℝ} (hc : 0 < c) (j k : A) (z : A → ℤ)
    (hm : 0 < volume (h.slab s g c j ∩ ((fun x => castVec z + x) ⁻¹' h.slab s g c k))) :
    0 < volume (h.band s j ∩ markSet (h.freq s) (h.band s k) z) := by
  let f := h.freq s
  let E := h.band s j ∩ markSet f (h.band s k) z
  have hf : hor f = 1 := h.freq_sum (h.freq_spec _)
  apply pos_iff_ne_zero.mpr
  intro hE
  apply hm.ne'
  have hu : volume (⋃ m : ℤ, (fun x => x + (-(m : ℝ)) • f) ⁻¹' E) = 0 :=
    measure_iUnion_null fun m => by rw [measure_preimage_add_right]; exact hE
  apply measure_mono_null _ hu
  rintro x ⟨hx,hy⟩
  let m := ⌊hor x⌋
  let y := x + (-(m : ℝ)) • f
  have h₀ : hor y ∈ Icc (0:ℝ) 1 := by
    rw [show hor y = Int.fract (hor x) by
      unfold y; rw [hor_add,hor_scale,hf,mul_one]; rfl]
    exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hh : proj f y = proj f x := proj_parallel _ _ hf _
  have hp : hor (piVec f z) = 0 := by
    rw [← proj_z,proj,sub_eq_add_neg,hor_add]
    simp only [hor,Pi.neg_apply,Finset.sum_neg_distrib,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
    change hor (castVec z) + -(hor (castVec z) * hor f) = 0
    rw [hf,mul_one,add_neg_cancel]
  refine mem_iUnion.mpr ⟨m,?_,?_⟩
  · apply h.in_band s j y _ h₀
    rw [show proj (h.freq s) y = proj f x from hh]
    exact (h.slab_spec s hg hc j hx).1
  · change piVec f z + y ∈ h.band s k
    apply h.in_band
    · have ht : proj f (piVec f z) = piVec f z := by rw [proj,hp,zero_smul,sub_zero]
      change proj f _ ∈ _
      rw [proj_add,ht,hh,← proj_z,← proj_add]
      exact (h.slab_spec s hg hc k (u := castVec z + x) hy).1
    · rw [hor_add,hp,zero_add]
      exact h₀

def NoEdge (σ : Seq A) (s : ℕ) (j k : A) (z : A → ℤ) : Prop :=
  ∀ (i : A) (p q t u : List A), block σ 0 s j = p ++ i :: t →
    block σ 0 s k = q ++ i :: u →
    counts p ≠ mat σ 0 s *ᵥ z + counts q

def CommonTime (g : A → ℝ) (j k : A) (z : A → ℤ) : Prop :=
  -(g k) < g ⬝ᵥ castVec z ∧ g ⬝ᵥ castVec z < g j

theorem PRIC.crossing_at (h : PRIC σ n l) (s : ℕ) {g : A → ℝ} (hg : ∀ a, 0 < g a)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (j k : A) (z : A → ℤ) (hne : z ≠ 0 ∨ j ≠ k)
    (hm : 0 < volume (h.slab s g c j ∩ ((fun x => castVec z + x) ⁻¹' h.slab s g c k))) :
    CommonTime g j k z ∧ NoEdge σ s j k z := by
  obtain ⟨x,hx,hy⟩ := nonempty_of_measure_ne_zero hm.ne'
  obtain ⟨ha,hb⟩ := (h.slab_spec s hg hc j hx).2
  obtain ⟨hd,he⟩ := (h.slab_spec s hg hc k (u := castVec z + x) hy).2
  rw [dotProduct_add] at hd he
  constructor
  · constructor <;> nlinarith [hg j,hg k]
  · intro i p q t u hj hk
    have hz : piVec (h.freq s) 0 = 0 := by ext a; simp [piVec]
    have hp := h.joint_slab s hg hc j k z hm
    have hne' : (0 : A → ℤ) ≠ z ∨ j ≠ k := hne.imp_left Ne.symm
    have hn := h.no_coincident_child 0 s 0 z i j k p q t u hj hk hne'
    rw [zero_add,hz,mulVec_zero,zero_add] at hn
    apply hn
    simp only [zero_add]
    exact hp

end Price.Directive
