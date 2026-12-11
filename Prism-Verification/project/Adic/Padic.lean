import Adic.Completion
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F) (p : Prime F)
instance certPrime : Fact p.val.Prime := ⟨(Nat.mem_primeFactors.mp p.property).1⟩
abbrev Local := Letter → ℤ_[p.val]
def emb : Population →+ Local p where
  toFun z i := z i
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp

theorem emb_dense : DenseRange (emb p) := DenseRange.piMap (f := fun _ : Letter =>
  (Int.cast : ℤ → ℤ_[p.val])) (fun _ => PadicInt.denseRange_intCast)

abbrev channel := (c.coord p).comp c.integer
abbrev digit (m : ℕ) := (c.residue m).comp (c.primary p.val).subtype

theorem digit_con (m : ℕ) : Continuous (c.digit p m) :=
  (c.res_con m).comp continuous_subtype_val

theorem exponent (m : ℕ) : ∃ k : ℕ, ∀ u, p.val^k • c.digit p m u = 0 := by
  let A := Set.range (c.digit p m)
  have ha : A.Finite := (c.bounded m).subset (by rintro _ ⟨u,rfl⟩; exact ⟨u.val,rfl⟩)
  let : Finite A := ha
  have he (x : A) : ∃ k : ℕ, p.val ^ k • x.val = 0 := by
    obtain ⟨v,hv⟩ := x.property
    rw [← hv]
    exact v.property m
  choose r hr using he
  obtain ⟨k,hk⟩ := Finite.exists_le r
  refine ⟨k,fun u => ?_⟩
  let x : A := ⟨c.digit p m u,Set.mem_range_self u⟩
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (hk x)
  change p.val^k • x.val = 0
  rw [hl,pow_add,mul_comm,mul_smul,hr,smul_zero]

theorem small (m : ℕ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ z, ‖emb p z‖ < ε → c.digit p m (c.channel p z) = 0 := by
  obtain ⟨k,hk⟩ := c.exponent p m
  have hp : 0 < p.val := (Nat.mem_primeFactors.mp p.property).1.pos
  have hε : 0 < (p.val : ℝ) ^ (-(k:ℤ)) := by positivity
  refine ⟨_,hε,fun z hz => ?_⟩
  have h (i : Letter) : (p.val : ℤ)^k ∣ z i :=
    (PadicInt.norm_int_le_pow_iff_dvd (p := p.val) (n := k) (k := z i)).mp
      ((pi_norm_lt_iff hε).mp hz i).le
  choose w hw using h
  have he : z = p.val^k • w := by
    funext i
    rw [hw,Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow]
  rw [he,map_nsmul,map_nsmul,hk]

def closedGraph := ((emb p).prod (c.channel p)).range.topologicalClosure
theorem graphClosed : IsClosed (c.closedGraph p : Set (Local p × c.primary p.val)) :=
  AddSubgroup.isClosed_topologicalClosure _
theorem graphInt (z : Population) : (emb p z,c.channel p z) ∈ c.closedGraph p :=
  AddSubgroup.le_topologicalClosure _ ⟨z,rfl⟩

theorem kernel {u : c.primary p.val} (h : (0,u) ∈ c.closedGraph p) : u = 0 := by
  apply Subtype.ext;apply Subtype.ext;apply Subtype.ext
  funext m
  change c.digit p m u = 0
  obtain ⟨ε,hε,hs⟩ := c.small p m
  let V : Set (Local p × c.primary p.val) := {x | ε ≤ ‖x.1‖} ∪ {x | c.digit p m x.2 = 0}
  have hv : IsClosed V := (isClosed_le continuous_const continuous_fst.norm).union
    (isClosed_eq ((c.digit_con p m).comp continuous_snd) continuous_const)
  have he : (0,u) ∈ V := by
    change (0,u) ∈ closure (Set.range (fun z => (emb p z,c.channel p z))) at h
    refine closure_minimal ?_ hv h
    rintro _ ⟨z,rfl⟩
    exact (le_or_gt ε ‖emb p z‖).imp id (hs z)
  exact he.resolve_left (by change ¬ ε ≤ ‖(0 : Local p)‖;simpa using hε)

theorem unique_p {v : Local p} {x y : c.primary p.val} (hx : (v,x) ∈ c.closedGraph p)
    (hy : (v,y) ∈ c.closedGraph p) : x = y := by
  have e := (c.closedGraph p).sub_mem hx hy
  change (v-v,x-y) ∈ c.closedGraph p at e
  rw [sub_self] at e
  exact sub_eq_zero.mp (c.kernel p e)

theorem exists_p (v : Local p) : ∃ u, (v,u) ∈ c.closedGraph p := by
  have he : v ∈ Prod.fst '' (c.closedGraph p : Set (Local p × c.primary p.val)) := by
    refine closure_minimal ?_ ((c.graphClosed p).isCompact.image continuous_fst).isClosed (emb_dense p v)
    rintro _ ⟨z,rfl⟩
    exact ⟨_,c.graphInt p z,rfl⟩
  obtain ⟨⟨_,u⟩,h,rfl⟩ := he
  exact ⟨_,h⟩

def padic : Local p →+ c.primary p.val where
  toFun v := (c.exists_p p v).choose
  map_zero' := c.unique_p p (c.exists_p p _).choose_spec (c.closedGraph p).zero_mem
  map_add' x y := c.unique_p p (c.exists_p p _).choose_spec
    ((c.closedGraph p).add_mem (c.exists_p p x).choose_spec (c.exists_p p y).choose_spec)

theorem padic_int (z : Population) : c.padic p (emb p z) = c.channel p z :=
  c.unique_p p (c.exists_p p _).choose_spec (c.graphInt p z)

theorem padic_con : Continuous (c.padic p) := by
  apply continuous_iff_isClosed.mpr
  intro U hU
  have he : c.padic p ⁻¹' U = Prod.fst '' ((c.closedGraph p : Set (Local p × c.primary p.val)) ∩
      Prod.snd ⁻¹' U) := by
    ext v
    constructor
    · intro h; exact ⟨(v,c.padic p v),⟨(c.exists_p p _).choose_spec,h⟩,rfl⟩
    · rintro ⟨⟨v,u⟩,⟨hv,hu⟩,rfl⟩
      change c.padic p v ∈ U
      rw [show c.padic p v = u from c.unique_p p (c.exists_p p _).choose_spec hv]
      exact hu
  rw [he]
  exact (((c.graphClosed p).inter (hU.preimage continuous_snd)).isCompact.image continuous_fst).isClosed

theorem padic_onto : Surjective (c.padic p) := by
  intro y
  let z : c.D := c.join (fun q => if h : p = q then h ▸ y else 0)
  have hz : c.coord p z = y := by
    change c.splitPrimes (c.splitPrimes.symm _) p = y
    rw [Homeomorph.apply_symm_apply]
    simp
  let U (m : ℕ) := {x : Local p | c.digit p m (c.padic p x) = c.digit p m y}
  have hc m : IsClosed (U m) := isClosed_eq ((c.digit_con p m).comp (c.padic_con p)) continuous_const
  have hd (m) : U (m+1) ⊆ U m := by
    intro x hx
    change c.residue (m+1) (c.padic p x).val = c.residue (m+1) y.val at hx
    change c.residue m (c.padic p x).val = c.residue m y.val
    rw [← c.res_down,hx,c.res_down]
  have he (m) : (U m).Nonempty := by
    obtain ⟨u,hu⟩ := c.digits z.val.val z.property (c.down z.val) m
    have hv : c.residue m (c.integer u - z) = 0 := by rw [map_sub,hu];exact sub_self _
    have hw := c.proj_vanish p m hv
    rw [map_sub,hz,AddSubgroup.coe_sub,map_sub,sub_eq_zero] at hw
    refine ⟨emb p u,?_⟩
    change c.digit p m (c.padic p (emb p u)) = _
    rw [c.padic_int]
    exact hw
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed U
    hd he (hc 0).isCompact hc
  exact ⟨x,Subtype.ext (Subtype.ext (Subtype.ext (funext (fun m => mem_iInter.mp hx m))))⟩

end Frame
end Prism
