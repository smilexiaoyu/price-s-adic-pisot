import CommonMatrix.Symbolic
import Price.Aligned
import Price.OneSide

open Price Price.Directive List Set Filter Topology Function
noncomputable section
namespace CommonMatrix
variable {A I : Type*} [Fintype A] [DecidableEq A] {F : Family A I}
variable [TopologicalSpace A] [DiscreteTopology A] {w : ℕ → I} {s : ℕ} {u : List A}

theorem PisotFamily.starts (h : PisotFamily F) (w : ℕ → I) (s : ℕ) (hu : u ∈ language (F.directive w) s) :
    ∃ y : space (F.directive w) s, Starts y u := by
  obtain ⟨x, hx⟩ := h.nonempty w s
  obtain ⟨m, hm⟩ := h.uniform_recurrence w s hu
  obtain ⟨k, hk, he⟩ := List.infix_iff_getElem?.mp (hm _ (hx 0 m) (by simp))
  refine ⟨translate k ⟨x,hx⟩, fun i hi => ?_⟩
  have hh := he i hi
  rw [length_window] at hk
  rw [window_at x 0 m (i+k) (by omega), zero_add, Nat.cast_add] at hh
  rw [getElem?_eq_getElem hi]
  exact hh.symm

omit [Fintype A] [DecidableEq A] in
private theorem closed_starts {σ : Price.Directive.Seq A} (w : List A) : IsClosed {x : space σ s | Starts x w} := by
  change IsClosed {x : space σ s | ∀ k, ∀ _ : k < w.length, w[k]? = some (x.val (k : ℤ))}
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro k
  apply isClosed_iInter
  intro _
  exact (isClosed_discrete {a : A | w[k]? = some a}).preimage
    ((continuous_apply (k : ℤ)).comp (continuous_subtype_val : Continuous (fun x : space σ s => x.val)))

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem PisotFamily.initial_at_le (h : PisotFamily F) (w : ℕ → I) {r k : ℕ} (hr : r ≤ k)
    {x : space (F.directive w) s} {a : A} (hx : Starts x (block (F.directive w) s k a)) :
    ∃ b, Starts x (block (F.directive w) s r b) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [block_append] at hx
  have hn := h.nonempty_block w (s+r) t a
  cases he : block (F.directive w) (s+r) t a with
  | nil => simp [he] at hn
  | cons b bs =>
    rw [he, flatMap_cons] at hx
    exact ⟨b, hx.take_left⟩

theorem PisotFamily.aligned (h : PisotFamily F) (w : ℕ → I) (s : ℕ) : ∃ x : space (F.directive w) s, Aligned x := by
  let C (k : ℕ) : Set (space (F.directive w) s) := {x | ∃ a, Starts x (block (F.directive w) s k a)}
  have hc (k : ℕ) : IsClosed (C k) := by
    change IsClosed {x : space (F.directive w) s | ∃ a, Starts x (block (F.directive w) s k a)}
    rw [show {x : space (F.directive w) s | ∃ a, Starts x (block (F.directive w) s k a)} =
        ⋃ a, {x : space (F.directive w) s | Starts x (block (F.directive w) s k a)} by ext; simp]
    exact isClosed_iUnion_of_finite fun _ => closed_starts _
  obtain ⟨a⟩ := h.alphabet
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun _ _ ⟨_,hw⟩ => h.initial_at_le w (Nat.le_succ _) hw)
    (fun k => by
      obtain ⟨z,hz⟩ := h.starts w s (show block (F.directive w) s k a ∈ language (F.directive w) s
        from ⟨k, a, infix_rfl⟩)
      exact ⟨z, a, hz⟩) (hc 0).isCompact hc
  exact ⟨x, mem_iInter.mp hx⟩

theorem PisotFamily.future_surjective (h : PisotFamily F) (w : ℕ → I) : Surjective (future (σ := F.directive w)) := by
  intro x
  choose y hy using fun m : ℕ => h.starts w 0 (x.property 0 m)
  have ht : Tendsto (fun m => future (y m)) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop i] with m hm
    have hi : i < (oneWindow x.val 0 m).length := by simpa [oneWindow] using hm
    simpa [future, oneWindow, hm] using (hy m i hi).symm
  exact (isCompact_range (continuous_future (F.directive w))).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun m => mem_range_self (y m))

end CommonMatrix
