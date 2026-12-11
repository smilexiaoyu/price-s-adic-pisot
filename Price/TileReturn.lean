import Price.Offsets

/-! # Two-sided approximation of corresponding compact tiles on returns -/
open Filter Topology Set
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ}

/-- Mutual point-to-set approximation, without a Hausdorff distance convention
for the empty set. -/
def Mutual {X : Type*} [PseudoMetricSpace X] (ε : ℝ) (U V : Set X) : Prop :=
  (∀ u ∈ U, ∃ v ∈ V, dist u v ≤ ε) ∧ (∀ v ∈ V, ∃ u ∈ U, dist u v ≤ ε)

theorem near_two_prefixes {E : Type*} [NormedAddCommGroup E] {p q u v : E}
    {ε : ℝ} (he : ‖p-q‖ ≤ ε/3) (hu : ‖u‖ ≤ ε/3) (hv : ‖v‖ ≤ ε/3) :
    dist (p+u) (q+v) ≤ ε := by
  rw [dist_eq_norm, add_sub_add_comm]
  apply (norm_add_le _ _).trans
  linarith [norm_sub_le u v]

theorem PRIC.tile_return (h : PRIC σ n l) (s : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (x : space σ s) (y : space σ (n k+s)), Aligned x → Aligned y →
      ∀ i, Mutual ε (tile (h.freq (n k+s)) y i) (tile (h.freq s) x i) := by
  have hd : 0 < ε/3 := by positivity
  filter_upwards [h.partial_return s hd,h.tiny_return s hd,
    (h.offset_length s).eventually (h.tiny_start s hd)] with k hp hn ho
  intro x y hx hy i
  let m := l k - s
  obtain ⟨z,hz⟩ := h.aligned (s+m)
  obtain ⟨w,hw⟩ := h.aligned (n k+s+m)
  have ea := h.tile_equation m y w hy hw i
  have eb := h.tile_equation m x z hx hz i
  dsimp only [m] at ea eb
  rw [h.offset_block s k] at ea
  constructor
  · intro u hu
    obtain ⟨j,p,t,v,heq,hv,rfl⟩ := (ea u).mp hu
    obtain ⟨a,ha⟩ := h.tile_nonempty z j
    exact ⟨_,(eb _).mpr ⟨j,p,t,a,heq,ha,rfl⟩, near_two_prefixes
      (hp j p (by rw [heq,List.length_append]; omega)) (hn w j v hv) (ho z j a ha)⟩
  · intro u hu
    obtain ⟨j,p,t,v,heq,hv,rfl⟩ := (eb u).mp hu
    obtain ⟨a,ha⟩ := h.tile_nonempty w j
    exact ⟨_,(ea _).mpr ⟨j,p,t,a,heq,ha,rfl⟩, near_two_prefixes
      (hp j p (by rw [heq,List.length_append]; omega)) (hn w j a ha) (ho z j v hv)⟩

end Price.Directive
