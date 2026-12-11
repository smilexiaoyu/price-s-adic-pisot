import Price.Contraction

/-! # Aligned bases and the self-affine equation for letter tiles -/

open Filter Topology List Set
noncomputable section
namespace Price.Directive

variable {A : Type*} {σ : Seq A} {s : ℕ}

/-- Every depth admits an initial supertile with its left endpoint at the origin. -/
def Aligned (x : space σ s) : Prop :=
  ∀ m : ℕ, ∃ j : A, Starts x (block σ s m j)

variable [Fintype A] [DecidableEq A] {n l : ℕ → ℕ}

/-- The projected incidence map from the deeper discrepancy coordinates. -/
def transverse (f : A → ℝ) (φ : Rule A) (v : A → ℝ) (i : A) : ℝ :=
  ∑ j, project f (φ j) i * v j

theorem continuous_transverse (f : A → ℝ) (φ : Rule A) : Continuous (transverse f φ) :=
  continuous_pi fun _ => continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

theorem PRIC.transverse_project (h : PRIC σ n l) (m : ℕ) (w : List A) :
    transverse (h.freq s) (block σ s m) (project (h.freq (s+m)) w) =
      project (h.freq s) (w.flatMap (block σ s m)) := by
  let φ := block σ s m
  let f := h.freq (s+m)
  have hpos : 0 < scale φ f := h.scale_pos m (h.freq_spec (s+m))
  ext i
  have hz : ∑ j, project (h.freq s) (φ j) i * f j = 0 := by
    simp only [project, sub_mul, Finset.sum_sub_distrib]
    have he : ∑ j, (φ j).length * h.freq s i * f j = scale φ f * h.freq s i := by
      unfold scale
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he, h.compatible s m]
    change _ - scale φ f * push φ f i = 0
    rw [push, mul_div_cancel₀ _ hpos.ne', sub_self]
  change (∑ j, project (h.freq s) (φ j) i * (num j w - w.length * f j)) = _
  calc
    _ = (∑ j, project (h.freq s) (φ j) i * num j w) -
          w.length * (∑ j, project (h.freq s) (φ j) i * f j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = project (h.freq s) (w.flatMap φ) i := by
      rw [hz, mul_zero, sub_zero, project, num_flat, len_flat, Finset.sum_mul,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by unfold project; ring

variable [TopologicalSpace A] [DiscreteTopology A]

omit [Fintype A] [DecidableEq A] in
private theorem closed_starts (w : List A) : IsClosed {x : space σ s | Starts x w} := by
  change IsClosed {x : space σ s | ∀ k, ∀ _ : k < w.length, w[k]? = some (x.val (k : ℤ))}
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro _
  exact (isClosed_discrete {a : A | w[k]? = some a}).preimage
    ((continuous_apply (k : ℤ)).comp (continuous_subtype_val : Continuous (fun x : space σ s => x.val)))

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem PRIC.initial_at_le (h : PRIC σ n l) {r k : ℕ} (hr : r ≤ k)
    {x : space σ s} {a : A} (hx : Starts x (block σ s k a)) :
    ∃ b, Starts x (block σ s r b) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [block_append] at hx
  have hn := h.nonempty_block (s+r) t a
  cases he : block σ (s+r) t a with
  | nil => simp [he] at hn
  | cons b bs =>
    rw [he, flatMap_cons] at hx
    exact ⟨b, hx.take_left⟩

theorem PRIC.aligned (h : PRIC σ n l) (s : ℕ) : ∃ x : space σ s, Aligned x := by
  let C (k : ℕ) : Set (space σ s) := {x | ∃ a, Starts x (block σ s k a)}
  have hc (k : ℕ) : IsClosed (C k) := by
    change IsClosed {x : space σ s | ∃ a, Starts x (block σ s k a)}
    rw [show {x : space σ s | ∃ a, Starts x (block σ s k a)} =
        ⋃ a, {x : space σ s | Starts x (block σ s k a)} by ext; simp]
    exact isClosed_iUnion_of_finite fun _ => closed_starts _
  obtain ⟨a⟩ := h.alphabet
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun _ _ ⟨_,hw⟩ => h.initial_at_le (Nat.le_succ _) hw)
    (fun k => ⟨h.mark s k a, a, h.mark_spec s k a⟩) (hc 0).isCompact hc
  exact ⟨x, mem_iInter.mp hx⟩

private theorem PRIC.aligned_lift_zero (h : PRIC σ n l) {x z : space σ s}
    (hx : Aligned x) (hz : Aligned z) : (h.prefixModel x).lift z = 0 := by
  let D := h.prefixModel x
  have hbase : D.lift x = 0 := D.unique_lift (D.lift_spec x) D.base_zero
  rw [← hbase]
  apply eq_of_forall_dist_le
  intro ε he
  have hδ : 0 < ε / 3 := by positivity
  have hm : ∀ᶠ k in atTop, ∀ i j, dist (h.center x (n k) i) (h.center x (n k) j) < ε/3 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => h.centers_merge x i j _ hδ
  obtain ⟨k,hk,hc⟩ := (hm.and (h.times.tendsto_atTop.eventually (h.close_center x hδ))).exists
  obtain ⟨i,hi⟩ := hz (n k)
  obtain ⟨j,hj⟩ := hx (n k)
  have h₁ := hc i z hi
  have h₂ := hk i j
  have h₃ := hc j x hj
  rw [dist_comm] at h₃
  have h₄ := (dist_triangle _ _ _).trans_lt (add_lt_add h₁ h₂)
  have h₅ := (dist_triangle _ _ _).trans_lt (add_lt_add h₄ h₃)
  exact h₅.le.trans (by linarith)

/-- The tile is independent of the choice of aligned origin at a fixed level. -/
theorem PRIC.tile_aligned_eq (h : PRIC σ n l) {x z : space σ s}
    (hx : Aligned x) (hz : Aligned z) (i : A) : tile (h.freq s) x i = tile (h.freq s) z i := by
  suffices one : ∀ (a b : space σ s), Aligned a → Aligned b →
      tile (h.freq s) a i ⊆ tile (h.freq s) b i from
    Subset.antisymm (one x z hx hz) (one z x hz hx)
  intro a b ha hb
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨k,hk,rfl⟩
  have ht := (h.prefixModel b).lift_spec a k
  change (h.prefixModel b).lift a + disp (h.freq s) a k ∈ tile (h.freq s) b (a.val k) at ht
  rwa [h.aligned_lift_zero hb ha, zero_add, show a.val k = i from hk] at ht

/-- A legal base with the inflated positive half of the given aligned word. -/
private theorem PRIC.inflated_origin (h : PRIC σ n l) (m : ℕ)
    (y : space σ (s+m)) (hy : Aligned y) :
    ∃ z : space σ s, Aligned z ∧ ∀ k, Starts z ((window y.val 0 k).flatMap (block σ s m)) := by
  let φ := block σ s m
  let C (k : ℕ) := {z : space σ s | Starts z ((window y.val 0 k).flatMap φ)}
  have hc (k : ℕ) : IsClosed (C k) := closed_starts _
  have hd (k : ℕ) : C (k+1) ⊆ C k := by
    intro z hz
    change Starts z ((window y.val 0 (k+1)).flatMap φ) at hz
    rw [window_snoc, flatMap_append] at hz
    exact hz.take_left
  have hn (k : ℕ) : (C k).Nonempty := h.starts s (inflate_mem (y.property 0 k))
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    hd hn (hc 0).isCompact hc
  have hw (k : ℕ) : Starts z ((window y.val 0 k).flatMap φ) := mem_iInter.mp hz k
  refine ⟨z, ?_, hw⟩
  intro r
  obtain ⟨a,ha⟩ := hy r
  have hstart := hw (block σ (s+m) r a).length
  rw [ha.window_eq] at hstart
  exact h.initial_at_le (k := m+r) (by omega) (by rwa [block_append])

private theorem exists_cut (b : ℕ → ℕ) (hb : b 0 = 0) (hg : ∀ k, k ≤ b k) (q : ℕ) :
    ∃ k, b k ≤ q ∧ q < b (k+1) := by
  have hex : ∃ k, q < b k := ⟨q+1, (Nat.lt_succ_self q).trans_le (hg _)⟩
  have hh := Nat.find_spec hex
  cases e : Nat.find hex with
  | zero => simp [e,hb] at hh
  | succ k =>
    refine ⟨k, le_of_not_gt (Nat.find_min hex (m := k) (by omega)), ?_⟩
    rwa [e] at hh

omit [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] in
private theorem Starts.at_cut {z : space σ s} {p t : List A} {i : A}
    (hz : Starts z (p ++ i :: t)) : z.val p.length = i := by
  have ht := hz p.length (by simp)
  simpa using ht.symm

/-- All possible prefixes for a fixed child letter form a finite set. -/
private def splits (φ : Rule A) (j i : A) : Set (List A) :=
  {p | ∃ t, φ j = p ++ i :: t}

omit [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A] in
private theorem finite_splits (φ : Rule A) (j i : A) : (splits φ j i).Finite := by
  apply (φ j).inits.finite_toSet.subset
  rintro p ⟨t,ht⟩
  exact (mem_inits _ _).2 ⟨i :: t, ht.symm⟩

/-- Equation (2) for independently chosen aligned bases at the two levels. -/
theorem PRIC.tile_equation (h : PRIC σ n l) (m : ℕ) (x : space σ s)
    (y : space σ (s+m)) (hx : Aligned x) (hy : Aligned y) (i : A) :
    ∀ u, u ∈ tile (h.freq s) x i ↔ ∃ (j : A) (p t : List A) (v : A → ℝ),
      block σ s m j = p ++ i :: t ∧ v ∈ tile (h.freq (s+m)) y j ∧
      u = project (h.freq s) p + transverse (h.freq s) (block σ s m) v := by
  let φ := block σ s m
  let f := h.freq s
  let g := h.freq (s+m)
  let F (p : List A) (v : A → ℝ) := project f p + transverse f φ v
  have hF (p : List A) : Continuous (F p) := continuous_const.add (continuous_transverse f φ)
  let R := ⋃ j, ⋃ p ∈ splits φ j i, F p '' tile g y j
  have hR : IsClosed R := isClosed_iUnion_of_finite fun j =>
    (finite_splits φ j i).isClosed_biUnion fun p _ => ((h.compact_tile y j).image (hF p)).isClosed
  have memR (u : A → ℝ) : u ∈ R ↔ ∃ j p t v, φ j = p ++ i :: t ∧ v ∈ tile g y j ∧ u = F p v := by
    simp only [R, mem_iUnion, mem_image]
    constructor
    · rintro ⟨j,p,⟨t,ht⟩,v,hv,he⟩
      exact ⟨j,p,t,v,ht,hv,he.symm⟩
    · rintro ⟨j,p,t,v,ht,hv,he⟩
      exact ⟨j,p,⟨t,ht⟩,v,hv,he.symm⟩
  obtain ⟨z,hz,hw⟩ := h.inflated_origin m y hy
  let P (k : ℕ) := (window y.val 0 k).flatMap φ
  have step (k : ℕ) : P (k+1) = P k ++ φ (y.val k) := by
    simp only [P, window_snoc, flatMap_append, flatMap_singleton]
  -- At a marked child the displacement splits into a whole-block part and an interior prefix.
  have point (k : ℕ) (p t : List A) {a : A} (hsplit : φ (y.val k) = p ++ a :: t) :
      z.val (P k ++ p).length = a ∧ disp f z (P k ++ p).length = F p (disp g y k) := by
    have hs := hw (k+1)
    change Starts z (P (k+1)) at hs
    rw [step, hsplit, ← append_assoc] at hs
    refine ⟨hs.at_cut, ?_⟩
    rw [disp, hs.take_left.window_eq, project_append, add_comm]
    exact congrArg (project f p + ·) (h.transverse_project m (window y.val 0 k)).symm
  have forward : tile f z i ⊆ R := by
    apply closure_minimal _ hR
    rintro _ ⟨q,hq,rfl⟩
    have hgrowth (k : ℕ) : k ≤ (P k).length := by
      simpa only [P, length_window, Nat.mul_one] using
        length_lower φ (window y.val 0 k) 1 (h.nonempty_block s m)
    obtain ⟨k,hlo,hhi⟩ := exists_cut (fun k => (P k).length) (by simp [P,window]) hgrowth q
    let w := φ (y.val k)
    let d := q - (P k).length
    have hd : d < w.length := by
      change q < (P (k+1)).length at hhi
      rw [step, length_append] at hhi
      change (P k).length ≤ q at hlo
      dsimp only [d,w]
      omega
    have hsplit : w = w.take d ++ w[d] :: w.drop (d+1) := by
      rw [getElem_cons_drop hd, take_append_drop]
    obtain ⟨ha,hdisp⟩ := point k _ _ hsplit
    have hlen : (P k ++ w.take d).length = q := by
      rw [length_append, length_take_of_le hd.le]
      exact Nat.add_sub_of_le hlo
    rw [hlen] at ha hdisp
    have hi : w[d] = i := ha.symm.trans hq
    rw [hi] at hsplit
    exact (memR _).2 ⟨y.val k, _, _, _, hsplit, prefix_mem g y k, hdisp⟩
  have backward : R ⊆ tile f z i := by
    intro u hu
    obtain ⟨j,p,t,v,ht,hv,rfl⟩ := (memR _).1 hu
    have hc : IsClosed (F p ⁻¹' tile f z i) := isClosed_closure.preimage (hF p)
    apply (closure_minimal (t := F p ⁻¹' tile f z i) _ hc : tile g y j ⊆ _) hv
    rintro _ ⟨k,hk,rfl⟩
    obtain ⟨ha,hdisp⟩ := point k p t (by rwa [show y.val k = j from hk])
    change F p (disp g y k) ∈ tile f z i
    rw [← hdisp, ← ha]
    exact prefix_mem _ _ _
  intro u
  rw [h.tile_aligned_eq hx hz i]
  exact (Iff.intro (@forward u) (@backward u)).trans (memR u)

end Price.Directive
