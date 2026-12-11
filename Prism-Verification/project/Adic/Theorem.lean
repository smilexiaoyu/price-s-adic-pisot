import Adic.Kernel
import Adic.Exchange
import Adic.OneSide

/-! # Mixed real and p-adic realization of the common-matrix S-adic shift

The only dynamical hypotheses at the public entry point are a common
primitive incidence matrix and its irreducible Pisot condition.
The direction sequence is arbitrary. All Haar measures below are on
the indicated topological groups, with the compact phase group normalized.
-/
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

open MeasureTheory

namespace Frame
variable (c : Frame F)

theorem quotient_topology (U : Set c.K) : IsOpen U ↔ IsOpen (c.q ⁻¹' U) := by
  refine ⟨fun h => h.preimage c.q_con,fun h => ?_⟩
  have he : c.draw ⁻¹' (c.q ⁻¹' U) = c.phase ⁻¹' U := by
    ext x; simp only [Set.mem_preimage,c.q_draw]
  have hp := h.preimage c.draw_con
  rw [he] at hp
  exact (c.con.isClosedMap.isQuotientMap c.con c.onto).isOpen_preimage.mp hp

theorem interior_nonempty [Nat.AtLeastTwo AlphabetSize.card] (i : Letter) :
    (interior (c.piece i)).Nonempty := by
  have h : [i] ∈ language (F.directive c.w) 0 := ⟨0,i,List.infix_rfl⟩
  obtain ⟨x,hx⟩ := c.d.ok.starts c.w 0 h
  have he : x.val 0 = i := by simpa using (hx 0 (by simp)).symm
  have hm : (c.piece i).Nonempty := ⟨_,x,he,rfl⟩
  rw [← c.regular i] at hm
  exact Set.Nonempty.of_closure hm

/-- The proof package retains all maps and all the measure-theoretic conclusions. -/
structure Result : Prop where
  two_sided : Nonempty (c.coding.MeasuredRealization c.Haar)
  one_sided : Nonempty (c.codingPlus.MeasuredRealization c.Haar)
  same_phase : ∀ x, c.phasePlus (future x) = c.phase x
  translation : ∀ x t, c.phase (c.T^[t] x) = c.phase x + t • c.stepK
  dense : DenseRange fun t : ℕ => t • c.stepK
  frequency : ∀ m, c.stepK.val m = red ((c.d.β ^ m)⁻¹ • c.d.f)
  quotient : Surjective c.q ∧ ∀ U, IsOpen U ↔ IsOpen (c.q ⁻¹' U)
  diagonal : ∀ e : c.E, c.q e = 0 ↔
    ∃ z : Population, (∑ i, z i) = 0 ∧ e.1.val = castZ z ∧ e.2.val.val = c.phi (castZ z)
  congruence : ∀ z u m, c.residue m (c.integer z) = c.residue m (c.integer u) ↔
    ∃ v : Population, z-u = F.matrix ^ m *ᵥ v
  inverse_limit : ∀ u : Tower Letter, u 0 = 0 →
    (∀ m k, act (F.matrix ^ k) (u (m+k)) = u m) → ∃! y, ∀ m, c.residue m y = u m
  prime_product : Continuous c.join ∧ Bijective c.join
  prime_chart : ∀ p : Prime F, Continuous (c.padic p) ∧ Surjective (c.padic p) ∧
    (∀ z, c.padic p (emb p z) = c.coord p (c.integer z)) ∧
    (∀ v, c.padic p v = 0 ↔ ∀ m, ∃ w, localMap F p m w = v)
  continuous_drawing : Continuous c.draw
  factor : ∀ x, c.q (c.draw x) = c.phase x
  prefix_coordinates : ∀ t, (c.draw (c.orb t)).1.val = castZ (population (c.pref t)) - t • c.d.f ∧
    (c.draw (c.orb t)).2 = c.integer (population (c.pref t))
  exchange : ∀ x, c.draw (c.T x) = c.draw x + c.move (x.val 0)
  rauzy : ∀ i, c.piece i = closure ((fun t => c.draw (c.orb t)) '' {t : ℕ | c.o.val (t:ℤ) = i})
  shape : ∀ i, IsCompact (c.piece i) ∧ (interior (c.piece i)).Nonempty ∧
    closure (interior (c.piece i)) = c.piece i ∧ c.volumeE (frontier (c.piece i)) = 0
  locally_finite : ∀ A : Set c.E, IsCompact A → {p : c.Labels | (c.patch p ∩ A).Nonempty}.Finite
  covers : ∀ e, ∃ p, e ∈ c.patch p
  interiors : ∀ p r, p ≠ r → Disjoint (interior (c.patch p)) (interior (c.patch r))
  multiplicity_one : ∀ᵐ e ∂c.volumeE, ∃! p, e ∈ c.patch p
  overlaps : c.coding.NullOverlaps c.Haar

theorem result [Nat.AtLeastTwo AlphabetSize.card] : c.Result where
  two_sided := ⟨c.realization⟩
  one_sided := ⟨c.realizationPlus⟩
  same_phase := c.commute
  translation := c.rotate
  dense := c.rot_dense
  frequency := c.freq
  quotient := ⟨c.q_onto,c.quotient_topology⟩
  diagonal := c.lattice
  congruence := c.remainder
  inverse_limit := c.complete
  prime_product := ⟨c.join_con,c.join_inj,c.join_surj⟩
  prime_chart p := ⟨c.padic_con p,c.padic_onto p,c.padic_int p,c.kernel_exact p⟩
  continuous_drawing := c.draw_con
  factor := c.q_draw
  prefix_coordinates t := ⟨(c.draw_prefix t).1,Subtype.ext (Subtype.ext (c.draw_prefix t).2)⟩
  exchange := c.exchange
  rauzy := c.prefix_closure
  shape i := ⟨c.piece_compact i,c.interior_nonempty i,c.regular i,c.boundary i⟩
  locally_finite _ := c.finite_labels
  covers := c.cover
  interiors _ _ := c.disjoint
  multiplicity_one := c.tiles
  overlaps := c.null
end Frame
end Prism

namespace Prism
open PaperLib.Pisot.Native
variable {d : ℕ}

def familyOf (σ : Price.Directive.Seq (Fin d)) (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ k, Price.Directive.incidence (σ k) = M) : Family (Fin d) (Set.range σ) :=
  ⟨Subtype.val,M,fun i => by obtain ⟨_,k,rfl⟩ := i; exact hM k⟩

def Geometric (hd : 2 ≤ d) (σ : Price.Directive.Seq (Fin d)) (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ k, Price.Directive.incidence (σ k) = M) : Prop :=
  let _ : AlphabetSize d := ⟨by omega⟩
  ∃ c : Frame (familyOf σ M hM), (familyOf σ M hM).directive c.w = σ ∧ c.Result

/-- All primitive common irreducible Pisot matrices, including all nonunits.
No recurrence condition on the sequence and no coincidence or tiling premise. -/
theorem all_directives (hd : 2 ≤ d) (σ : Price.Directive.Seq (Fin d)) (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ k, Price.Directive.incidence (σ k) = M)
    (hp : Primitive M) (hi : IrreduciblePisot M) : Geometric hd σ M hM := by
  classical
  let _ : AlphabetSize d := ⟨by omega⟩
  let _ : Nat.AtLeastTwo AlphabetSize.card := ⟨hd⟩
  let _ : Finite (Set.range σ) := Nonunit.finite_rules σ M hM
  let _ := Fintype.ofFinite (Set.range σ)
  let _ := (Set.range_nonempty σ).to_subtype
  let G := familyOf σ M hM
  have ok : DataOK G := ⟨by simpa using hd,hp,Nonunit.det_ne_zero M hi,hi⟩
  let w := Set.rangeFactorization σ
  obtain ⟨model⟩ := ok.model
  obtain ⟨x,hx⟩ := aligned w ok 0
  let c : Frame G := ⟨model,w,x,hx⟩
  exact ⟨c,rfl,c.result⟩
end Prism

