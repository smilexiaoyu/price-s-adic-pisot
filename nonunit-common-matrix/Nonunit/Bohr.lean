import Nonunit.Returns
open Function Filter Set Finset
open scoped Topology
noncomputable section
namespace Nonunit

theorem Near.torus {P : ℕ → Prop} (h : Near P) :
    ∃ (S : Finset UnitAddCircle) (α : UnitAddTorus S) (δ : ℝ), 0 < δ ∧
      ∀ n : ℕ, ‖n • α‖ < δ → P n := by
  obtain ⟨S,δ,hδ,h⟩ := h
  let α : UnitAddTorus S := fun i => i.val
  refine ⟨S,α,δ,hδ,fun n hn => h n fun a ha => ?_⟩
  exact lt_of_le_of_lt (norm_le_pi_norm (n • α) (⟨a,ha⟩ : S)) hn

theorem returns {D : Type*} [Fintype D] (α : UnitAddTorus D) {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∃ i < M, ‖(n+i) • α‖ < δ := by
  classical
  let u (n : ℕ) := n • α
  obtain ⟨s,hsub,hfin,hcover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_univ.totallyBounded.subset (subset_univ (Set.range u))) δ hd
  have ex (x : s) : ∃ m, u m = x.val := hsub x.property
  choose a ha using ex
  let _ := hfin.fintype
  let K := univ.sup a
  refine ⟨K+1,by omega,fun n => ?_⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hcover (mem_range_self (f := u) (n+K)))
  obtain ⟨hs,h⟩ := mem_iUnion.mp hx
  let y : s := ⟨x,hs⟩
  have hk : a y ≤ K := le_sup (f := a) (mem_univ _)
  refine ⟨K-a y,by omega,?_⟩
  rw [Metric.mem_ball,dist_eq_norm,← show u (a y) = x from ha y] at h
  unfold u at h
  rw [show n+K = n+(K-a y)+a y by omega,add_smul,add_sub_cancel_right] at h
  exact h

theorem Near.syndetic {P : ℕ → Prop} (h : Near P) :
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∃ i < M, P (n+i) := by
  obtain ⟨S,α,δ,hδ,hp⟩ := h.torus
  obtain ⟨M,hm,hr⟩ := returns α hδ
  exact ⟨M,hm,fun n => by
    obtain ⟨i,hi,hh⟩ := hr n
    exact ⟨i,hi,hp _ hh⟩⟩

end Nonunit
