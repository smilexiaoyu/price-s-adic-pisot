import Nonunit.Pure
import Nonunit.Target

open List Price Price.Directive CommonMatrix Function Filter Set Topology
namespace Nonunit

section Future
variable {A I : Type*} [Fintype A] [DecidableEq A] {F : Family A I}
  [TopologicalSpace A] [DiscreteTopology A] {s : ℕ} {u : List A}

theorem DataOK.starts (h : DataOK F) (w : ℕ → I) (s : ℕ) (hu : u ∈ language (F.directive w) s) :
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

theorem DataOK.future_surjective (h : DataOK F) (w : ℕ → I) : Surjective (future (σ := F.directive w)) := by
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

end Future

section Transfer
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {T : X → X} {S : Y → Y} {p : X → Y}

theorem Mean.factor (h : Mean T) (hc : Continuous p) (ho : Surjective p) (hs : Semiconj p T S) :
    Mean S := by
  intro g hg ε hε
  let G : C(X × X,ℝ) := ⟨fun z => g (p z.1,p z.2),by fun_prop⟩
  obtain ⟨R,hR,hr⟩ := h G (fun x => hg (p x)) ε hε
  refine ⟨R,hR,hr.mono fun k hk y => ?_⟩
  obtain ⟨x,rfl⟩ := ho y
  have he (n : ℕ) (z : X) : p (T^[n] z) = S^[n] (p z) := hs.iterate_right n z
  simpa only [G,ContinuousMap.coe_mk,he] using hk x

theorem dense_factor (h : ∀ x, DenseRange fun n : ℕ => T^[n] x) (hc : Continuous p)
    (ho : Surjective p) (hs : Semiconj p T S) (y : Y) : DenseRange fun n : ℕ => S^[n] y := by
  obtain ⟨x,rfl⟩ := ho y
  have e : (fun n : ℕ => S^[n] (p x)) = p ∘ (fun n : ℕ => T^[n] x) :=
    funext fun n => (hs.iterate_right n x).symm
  rw [e]
  exact ho.denseRange.comp (h x) hc

end Transfer
open PaperLib.Pisot.Native

variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

theorem Gaps.mean {σ : Price.Directive.Seq Letter} (h : Gaps σ) : Mean (shift σ 0) := by
  have hc : Chunks (shift σ 0) (fun x => x.val) := by
    obtain ⟨C,hC,h⟩ := h
    refine ⟨C,hC,fun R hR => (h R hR).mono fun k hk x z => ?_⟩
    obtain ⟨j,hj,he⟩ := hk _ (x.property z (k+C*R)) (by simp)
    refine ⟨j,hj,fun t ht => ?_⟩
    have hl : j*R+t < C*R := by
      have := Nat.mul_le_mul_right R (show j+1 ≤ C from hj)
      rw [Nat.succ_mul] at this
      omega
    have hh := he t ht
    rw [window_at _ _ _ _ (by omega),window_at _ _ _ _ (by omega)] at hh
    rw [shift_iterate,shift_iterate]
    exact Option.some.inj hh
  exact hc.sparse.mean (fun i => (continuous_apply i).comp continuous_subtype_val)
    Subtype.val_injective

theorem DataOK.both [Nonempty I] [Fintype I] [Nat.AtLeastTwo AlphabetSize.card]
    (h : DataOK F) (w : ℕ → I) :
    PureSystem (shift (F.directive w) 0) ∧ PureSystem (oneShift (F.directive w)) := by
  obtain ⟨d⟩ := h.model
  have hm := (d.gaps w).mean
  let _ := (h.nonempty w 0).to_subtype
  let _ : Nonempty (oneSpace (F.directive w)) := Nonempty.map future inferInstance
  have hs : Semiconj future (shift (F.directive w) 0) (oneShift (F.directive w)) :=
    fun x => future_shift x
  have hc := continuous_future (F.directive w)
  have ho := h.future_surjective w
  exact ⟨hm.pure (Price.Directive.shift (F.directive w) 0).continuous (h.minimal w 0),
    (hm.factor hc ho hs).pure (continuous_oneShift _) (dense_factor (h.minimal w 0) hc ho hs)⟩

end Nonunit
