import Price.Crossing
import Price.FiniteSlabs

/-! # A fixed pair of edges obstructing degree one -/
open Filter Topology Set MeasureTheory
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ} {h : PRIC σ n l}

theorem LimitSystem.persistent_pair (L : LimitSystem h) (hd : 1 < h.degree) :
    ∃ (j k : A) (z : A → ℤ), (z ≠ 0 ∨ j ≠ k) ∧ CommonTime L.g j k z ∧
      ∃ᶠ r in atTop, NoEdge σ (L.cut r) j k z := by
  have hh : 0 < h.degree := zero_lt_one.trans hd
  obtain ⟨c,hc,hc'⟩ := exists_between ((div_lt_one hh).mpr hd)
  have hp : 0 < c := (div_pos one_pos hh).trans hc
  obtain ⟨S,hS,hpool⟩ := L.finite_pool hp
  let E := (univ : Set A) ×ˢ ((univ : Set A) ×ˢ S)
  have he : E.Finite := finite_univ.prod (finite_univ.prod hS)
  let P (v : A × A × (A → ℤ)) (r : ℕ) :=
    (v.2.2 ≠ 0 ∨ v.1 ≠ v.2.1) ∧ CommonTime L.g v.1 v.2.1 v.2.2 ∧
      NoEdge σ (L.cut r) v.1 v.2.1 v.2.2
  have hev (r : ℕ) : ∃ v ∈ E, P v r := by
    have hv : 1 < ∑ i, volume.real (h.slab (L.cut r) L.g c i) := by
      rw [h.slab_total _ L.positive hp]
      exact (div_lt_iff₀ hh).mp hc
    obtain ⟨j,k,z,hne,hm⟩ := lattice_packing _ (h.slab_compact _ _ _) hv
    obtain ⟨x,hx,hy⟩ := nonempty_of_measure_ne_zero hm.ne'
    exact ⟨(j,k,z),⟨mem_univ _,mem_univ _,hpool r j k z x hx hy⟩,
      hne,h.crossing_at (L.cut r) L.positive hp hc' j k z hne hm⟩
  obtain ⟨⟨j,k,z⟩,_,hfreq⟩ := (frequently_exists_finite (l := atTop) he (p := P)).mp
    (Frequently.of_forall hev)
  obtain ⟨_,hne,ht,_⟩ := hfreq.exists
  exact ⟨j,k,z,hne,ht,hfreq.mono fun _ hr => hr.2.2⟩

/-- Only an eventual *single exact common edge* per fixed overlapping pair is needed.
The quantifier on L is existential. -/
def Coalesces (L : LimitSystem h) : Prop :=
  ∀ (j k : A) (z : A → ℤ), (z ≠ 0 ∨ j ≠ k) → CommonTime L.g j k z →
    ∀ᶠ r in atTop, ¬NoEdge σ (L.cut r) j k z

theorem LimitSystem.degree_one (L : LimitSystem h) (hc : Coalesces L) : h.degree = 1 := by
  refine le_antisymm (le_of_not_gt fun hd => ?_) h.one_le_degree
  obtain ⟨j,k,z,hne,ht,hp⟩ := L.persistent_pair hd
  exact hp (hc j k z hne ht)

variable [MeasurableSpace A] [BorelSpace A]

theorem reduction_to_coalescence (hs : ∀ (τ : Seq A) (a b : ℕ → ℕ) (H : PRIC τ a b),
    RecurrentLeft τ a → ∃ L : LimitSystem H, Coalesces L) : PRICEConjecture A := by
  apply reduction_to_degree
  intro τ a b H hE
  obtain ⟨L,hL⟩ := hs τ a b H hE
  exact (L.degree_one hL).le

end Price.Directive
