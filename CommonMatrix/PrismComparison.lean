import CommonMatrix.PrismGraph

open Matrix Filter Topology Set Finset Metric MeasureTheory
open Price Price.Directive
noncomputable section
namespace CommonMatrix
variable {A I : Type*} [Fintype A] [DecidableEq A] {F : Family A I}

def FrequencyData.radius (d : FrequencyData F) (n : ℕ) : ℝ :=
  (∑ i, ∑ j, |columnError F.matrix d.freq n i j|) * |d.bound|

theorem FrequencyData.radius_nonneg (d : FrequencyData F) (n : ℕ) : 0 ≤ d.radius n :=
  mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)

theorem FrequencyData.radius_zero (d : FrequencyData F) : Tendsto d.radius atTop (𝓝 0) :=
  ((summable_sum (fun i _ => summable_sum fun j _ => d.decay i j)).mul_right |d.bound|).tendsto_atTop_zero

theorem FrequencyData.small_tail (d : FrequencyData F) (v : ℕ → I) (s m : ℕ)
    {z : A → ℝ} (hz : ∀ j, |z j| ≤ d.bound) :
    ‖transverse d.freq (block (F.directive v) s m) z‖ ≤ d.radius m := by
  rw [pi_norm_le_iff_of_nonneg (d.radius_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  have he := F.project_block v s m d.freq i
  change |∑ j, _ * z j| ≤ _
  calc
    _ ≤ ∑ j, |project d.freq (block (F.directive v) s m j) i * z j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |columnError F.matrix d.freq m i j| * |d.bound| := by
      apply sum_le_sum
      intro j _
      rw [abs_mul, he]
      exact mul_le_mul_of_nonneg_left ((hz j).trans (le_abs_self _)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (single_le_sum
        (fun k _ => sum_nonneg (fun j _ => abs_nonneg (columnError F.matrix d.freq m k j)))
        (mem_univ i)) (abs_nonneg _)

variable [TopologicalSpace A] [DiscreteTopology A]

theorem FrequencyData.price_tile_eq (d : FrequencyData F) {v : ℕ → I} {n l : ℕ → ℕ}
    (H : PRIC (F.directive v) n l) (s m : ℕ) (i : A) (u : A → ℝ) :
    u ∈ tile d.freq (H.origin s) i ↔
    ∃ j p t z, block (F.directive v) s m j = p ++ i :: t ∧
      z ∈ tile d.freq (H.origin (s+m)) j ∧
      u = project d.freq p + transverse d.freq (block (F.directive v) s m) z := by
  simpa only [← d.freq_eq H s, ← d.freq_eq H (s+m)] using
    H.tile_equation m _ _ (H.origin_spec s) (H.origin_spec (s+m)) i u

/-- Each prefix mark of a supertile is within the common contraction radius
of an actual aligned PRICE tile point at the fine level. -/
theorem FrequencyData.shadow_mark (d : FrequencyData F) {v : ℕ → I} {n l : ℕ → ℕ}
    (H : PRIC (F.directive v) n l) (s m : ℕ) {i j : A} {p t : List A}
    (hp : block (F.directive v) s m j = p ++ i :: t) :
    ∃ z ∈ tile d.freq (H.origin s) i, dist (project d.freq p) z ≤ d.radius m := by
  obtain ⟨y,hy⟩ := H.tile_nonempty (H.origin (s+m)) j
  rw [← d.freq_eq H (s+m)] at hy
  refine ⟨_, (d.price_tile_eq H s m i _).mpr ⟨j,p,t,y,hp,hy,rfl⟩, ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
  exact d.small_tail v s m (d.tile_bound _ _ hy)

/-- Two observed prisms over the same initial supertiles are close in the
ambient coordinates. The vertical parameter is copied exactly. -/
theorem FrequencyData.close_prisms (d : FrequencyData F) {v w : ℕ → I} {n l n' l' : ℕ → ℕ}
    (H : PRIC (F.directive v) n l) (H' : PRIC (F.directive w) n' l') (s r m : ℕ)
    (he : block (F.directive v) s m = block (F.directive w) r m) (i : A) {z : A → ℝ}
    (hz : z ∈ prism d.freq (tile d.freq (H.origin s) i)) :
    ∃ y ∈ prism d.freq (tile d.freq (H'.origin r) i), dist z y ≤ 2 * d.radius m := by
  obtain ⟨u,hu,t,ht,rfl⟩ := hz
  obtain ⟨j,p,q,x,hp,hx,rfl⟩ := (d.price_tile_eq H s m i u).mp hu
  obtain ⟨y,hy,hclose⟩ := d.shadow_mark H' r m (he ▸ hp)
  refine ⟨y + t • d.freq, ⟨y,hy,t,ht,rfl⟩, ?_⟩
  rw [dist_add_right]
  have hh := dist_triangle (project d.freq p + transverse d.freq (block (F.directive v) s m) x)
    (project d.freq p) y
  rw [dist_eq_norm (project d.freq p + _) (project d.freq p), add_sub_cancel_left] at hh
  linarith [d.small_tail v s m (d.tile_bound _ _ hx)]

variable [TopologicalSpace I] [DiscreteTopology I]

/-- At an actual PRICE directive, closure of the total graph adds no prism
points to the observed level-zero fiber. -/
theorem FrequencyData.fiber_subset_price (d : FrequencyData F) {w : ℕ → I} {n l : ℕ → ℕ}
    (H : PRIC (F.directive w) n l) (i : A) :
    d.fiber w i ⊆ prism d.freq (tile d.freq (H.origin 0) i) := by
  intro z hz
  rw [← (d.prism_compact (H.origin 0) i).isClosed.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hsmall : ∀ᶠ m in atTop, d.radius m < ε / 4 :=
    d.radius_zero.eventually_lt_const (by positivity)
  obtain ⟨m,hm⟩ := hsmall.exists
  let U : Set (ℕ → I) := {u | ∀ k : Fin m, u k = w k}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall]
    apply isOpen_iInter_of_finite
    intro k
    exact (isOpen_discrete {w k}).preimage (continuous_apply (A := fun _ : ℕ => I) (k : ℕ))
  have hmem : (w,z) ∈ U ×ˢ ball z (ε/2) := ⟨fun _ => rfl, mem_ball_self (by positivity)⟩
  obtain ⟨⟨w',z'⟩, ⟨hw',hz'⟩, v,s,a,b,G,hw,hg⟩ :=
    mem_closure_iff.mp hz _ (hU.prod isOpen_ball) hmem
  have he : block (F.directive v) s m = block (F.directive w) 0 m := by
    apply block_eq_of_match
    intro k hk
    have eq := hw' (⟨k,hk⟩ : Fin m)
    change w' = tail v s at hw
    simpa [hw, tail] using eq
  obtain ⟨y,hy,hd⟩ := d.close_prisms G H s 0 m he i hg
  exact ⟨y,hy, (dist_triangle z z' y).trans_lt (by
    have hh : dist z z' < ε/2 := dist_comm z' z ▸ hz'
    linarith)⟩

theorem FrequencyData.fiber_eq_price (d : FrequencyData F) {w : ℕ → I} {n l : ℕ → ℕ}
    (H : PRIC (F.directive w) n l) (i : A) :
    d.fiber w i = H.band 0 i := by
  change _ = prism (H.freq 0) (tile (H.freq 0) (H.origin 0) i)
  rw [← d.freq_eq H 0]
  refine Subset.antisymm (d.fiber_subset_price H i) (fun z hz => subset_closure ?_)
  exact ⟨w,0,n,l,H,by funext k; simp [tail],hz⟩

end CommonMatrix
