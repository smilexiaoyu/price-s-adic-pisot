import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Order.Zorn
import Mathlib.Logic.Function.Iterate

/-! # Extending bounds from recurrent points

An upper semicontinuous observable that does not decrease along a continuous
map on a compact space is bounded by its values on recurrent points.  No
continuity of the observable, invariant measure, or density of recurrent
points is assumed.
-/

open Set Function Filter Topology

namespace CommonMatrix

variable {X : Type*} [TopologicalSpace X] {T : X → X}

/-- Return to every neighbourhood at arbitrarily large nonnegative times. -/
def RecurrentPoint (T : X → X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∀ N : ℕ,
    ∃ n : ℕ, N ≤ n ∧ T^[n] x ∈ U

/-- A nonempty compact invariant set contains a recurrent point. -/
theorem exists_recurrentPoint_of_isCompact [T2Space X]
    (hT : Continuous T) {K : Set X} (hK : IsCompact K)
    (hne : K.Nonempty) (hTK : MapsTo T K K) :
    ∃ x ∈ K, RecurrentPoint T x := by
  classical
  let S : Set (Set X) :=
    {Y | Y ⊆ K ∧ IsClosed Y ∧ Y.Nonempty ∧ MapsTo T Y Y}
  have hKS : K ∈ S := ⟨Subset.rfl, hK.isClosed, hne, hTK⟩
  have hchain : ∀ c ⊆ S, IsChain (fun a b : Set X => a ⊆ b) c →
      c.Nonempty → ∃ Y ∈ S, ∀ Z ∈ c, Y ⊆ Z := by
    intro c hc hcc hcne
    let : Nonempty c := hcne.to_subtype
    let Y : Set X := ⋂ z : c, (z : Set X)
    have hYsub (z : c) : Y ⊆ z := iInter_subset (fun z : c => (z : Set X)) z
    have hYclosed : IsClosed Y := isClosed_iInter fun z => (hc z.property).2.1
    have hYne : Y.Nonempty := by
      apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      · intro s t
        rcases hcc.total s.property t.property with h | h
        · exact ⟨s, Subset.rfl, h⟩
        · exact ⟨t, h, Subset.rfl⟩
      · intro z
        exact (hc z.property).2.2.1
      · intro z
        exact hK.of_isClosed_subset (hc z.property).2.1 (hc z.property).1
      · intro z
        exact (hc z.property).2.1
    have hYmem : Y ∈ S := by
      refine ⟨?_, hYclosed, hYne, ?_⟩
      · obtain ⟨z, hz⟩ := hcne
        exact (hYsub ⟨z, hz⟩).trans (hc hz).1
      · intro x hx
        exact mem_iInter.mpr fun z => (hc z.property).2.2.2 (hYsub z hx)
    exact ⟨Y, hYmem, fun z hz => hYsub ⟨z, hz⟩⟩
  obtain ⟨Y, hYK, hYmin⟩ := zorn_superset_nonempty S hchain K hKS
  have hY := hYmin.prop
  obtain ⟨x, hx⟩ := hY.2.2.1
  refine ⟨x, hYK hx, ?_⟩
  intro U hU hxU N
  let O : Set X := range (fun m : ℕ => T^[N + m] x)
  have hiter : ∀ m : ℕ, T^[m] x ∈ Y := by
    intro m
    induction m with
    | zero => exact hx
    | succ m hm =>
      rw [iterate_succ_apply']
      exact hY.2.2.2 hm
  have hOY : O ⊆ Y := by
    rintro _ ⟨m, rfl⟩
    exact hiter _
  have hCY : closure O ⊆ Y := closure_minimal hOY hY.2.1
  have hCO : closure O ∈ S := by
    refine ⟨hCY.trans hYK, isClosed_closure, ?_, ?_⟩
    · exact (range_nonempty (fun m : ℕ => T^[N + m] x)).closure
    · have hmap : O ⊆ T ⁻¹' closure O := by
        rintro _ ⟨m, rfl⟩
        apply subset_closure
        refine ⟨m + 1, ?_⟩
        change T^[N + (m + 1)] x = T (T^[N + m] x)
        rw [← Nat.add_assoc, iterate_succ_apply']
      exact closure_minimal hmap (isClosed_closure.preimage hT)
  have hYC : Y ⊆ closure O := hYmin.le_of_le hCO hCY
  obtain ⟨y, hyU, m, hm⟩ := mem_closure_iff.mp (hYC hx) U hU hxU
  refine ⟨N + m, Nat.le_add_right _ _, ?_⟩
  change T^[N + m] x = y at hm
  rw [hm]
  exact hyU

/-- An upper semicontinuous nondecreasing observable is bounded everywhere
by any upper bound that holds at all recurrent points. -/
theorem upperSemicontinuous_le_of_recurrent [CompactSpace X] [T2Space X]
    {Y : Type*} [LinearOrder Y] (hT : Continuous T)
    {r : X → Y} (hr : UpperSemicontinuous r)
    (hmono : ∀ x, r x ≤ r (T x)) {c : Y}
    (hrec : ∀ x, RecurrentPoint T x → r x ≤ c) :
    ∀ x, r x ≤ c := by
  intro x
  have hK : IsCompact {y | r x ≤ r y} := (hr.isClosed_preimage (r x)).isCompact
  obtain ⟨y, hy, hry⟩ := exists_recurrentPoint_of_isCompact hT hK ⟨x, le_rfl⟩
    (fun y hy => hy.trans (hmono y))
  exact hy.trans (hrec y hry)

/-- The constant-value version, convenient for normalized tile volumes. -/
theorem upperSemicontinuous_eq_of_recurrent [CompactSpace X] [T2Space X]
    {Y : Type*} [LinearOrder Y] (hT : Continuous T)
    {r : X → Y} (hr : UpperSemicontinuous r)
    (hmono : ∀ x, r x ≤ r (T x)) {c : Y}
    (hlower : ∀ x, c ≤ r x)
    (hrec : ∀ x, RecurrentPoint T x → r x = c) :
    ∀ x, r x = c := by
  intro x
  exact le_antisymm
    (upperSemicontinuous_le_of_recurrent hT hr hmono (fun y hy => (hrec y hy).le) x)
    (hlower x)

end CommonMatrix
