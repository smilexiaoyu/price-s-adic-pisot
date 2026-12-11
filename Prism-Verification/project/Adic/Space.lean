import Adic.Plane
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

def H (n : ℕ) [AlphabetSize n] : AddSubgroup (V Letter) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, (x+y) i = 0
    rw [show (fun i => (x+y) i) = fun i => x i + y i from rfl,sum_add_distrib,
      show ∑ i, x i = 0 from hx,show ∑ i, y i = 0 from hy,zero_add]
  neg_mem' := by
    intro x hx
    change ∑ i, (-x) i = 0
    simp only [Pi.neg_apply,sum_neg_distrib,show ∑ i, x i = 0 from hx,neg_zero]

def D : AddSubgroup c.K where
  carrier := {a | a.val 0 = 0}
  zero_mem' := rfl
  add_mem' := by
    intro x y hx hy
    change x.val 0 + y.val 0 = 0
    rw [show x.val 0 = 0 from hx,show y.val 0 = 0 from hy,zero_add]
  neg_mem' := by
    intro x hx
    change -x.val 0 = 0
    rw [show x.val 0 = 0 from hx,neg_zero]

instance : CompactSpace c.D := isCompact_iff_compactSpace.mp
  (isClosed_eq ((continuous_apply 0).comp (continuous_subtype_val : Continuous fun y : c.K => y.val))
    (continuous_const (y := 0))).isCompact

abbrev E := (H n) × c.D

def lin : H n →+ c.K where
  toFun v := ⟨c.phi v.val,c.plane v.val v.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

theorem lin_con : Continuous c.lin := (c.phi_con.comp continuous_subtype_val).subtype_mk _

def q : c.E →+ c.K where
  toFun x := x.2.val - c.lin x.1
  map_zero' := by change (0:c.K) - c.lin 0 = 0; simp
  map_add' x y := by
    change x.2.val + y.2.val - c.lin (x.1+y.1) = x.2.val - c.lin x.1 + (y.2.val - c.lin y.1)
    rw [map_add];abel

theorem q_con : Continuous c.q :=
  (continuous_subtype_val.comp continuous_snd).sub (c.lin_con.comp continuous_fst)

def vector (x : c.X) : H n := ⟨c.g x,c.g_sum x⟩
def draw (x : c.X) : c.E :=
  (c.vector x, ⟨c.phase x + c.lin (c.vector x), by
    change (c.phase x).val 0 + c.phi (c.g x) 0 = 0
    rw [c.phi_zero]; exact c.first (c.graph x)⟩)

theorem draw_con : Continuous c.draw := by
  have hv : Continuous c.vector := c.gcont.subtype_mk _
  exact hv.prodMk ((c.con.add (c.lin_con.comp hv)).subtype_mk _)

theorem q_draw (x : c.X) : c.q (c.draw x) = c.phase x := add_sub_cancel_right _ _

theorem q_onto : Surjective c.q := by
  intro y
  obtain ⟨x,rfl⟩ := c.onto y
  exact ⟨_,c.q_draw x⟩

theorem draw_prefix (t : ℕ) :
    (c.draw (c.orb t)).1.val = castZ (population (c.pref t)) - t • c.d.f ∧
    (c.draw (c.orb t)).2.val.val = c.phi (castZ (population (c.pref t))) := by
  refine ⟨c.formula t,?_⟩
  change (c.phase (c.orb t)).val + c.phi (c.g (c.orb t)) = _
  rw [c.phase_orb,c.formula,map_sub,map_nsmul]
  change t • c.phi c.d.f + _ = _
  abel

theorem lattice (e : c.E) : c.q e = 0 ↔
    ∃ z : Population, (∑ i, z i) = 0 ∧ e.1.val = castZ z ∧ e.2.val.val = c.phi (castZ z) := by
  change e.2.val - c.lin e.1 = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro he
    have h0 : e.2.val.val 0 = 0 := e.2.property
    have hz : red e.1.val = 0 := by
      rw [he] at h0
      exact (c.phi_zero _).symm.trans h0
    obtain ⟨z,hz⟩ := (red_zero _).mp hz
    refine ⟨z,?_,hz.symm,by rw [hz,he];rfl⟩
    have hu : (∑ i, (z i : ℝ)) = 0 := by
      change (∑ i, castZ z i) = 0
      rw [hz]
      exact e.1.property
    exact_mod_cast hu
  · rintro ⟨z,_,he,hz⟩
    apply Subtype.ext
    change e.2.val.val = c.phi e.1.val
    rw [he,hz]

theorem remainder (z u : Population) (m : ℕ) :
    c.phi (castZ z) m = c.phi (castZ u) m ↔
      ∃ v : Population, z-u = F.matrix ^ m *ᵥ v := by
  have hc : castZ (z-u) = castZ z - castZ u := by funext i; simp [castZ]
  rw [← sub_eq_zero,← Pi.sub_apply,← map_sub,← hc]
  constructor
  · intro h
    change red ((Rmat (F.matrix ^ m))⁻¹ *ᵥ castZ (z-u)) = 0 at h
    obtain ⟨v,hv⟩ := (red_zero _).mp h
    have he := congrArg (fun x => Rmat (F.matrix ^ m) *ᵥ x) hv
    simp only [cast_mat,mulVec_mulVec,Matrix.mul_nonsing_inv _ (c.unit m),one_mulVec] at he
    refine ⟨v,?_⟩
    funext i
    exact_mod_cast (show ((z-u) i : ℝ) = ((F.matrix ^ m *ᵥ v) i : ℝ) from congrFun he.symm i)
  · rintro ⟨v,hv⟩
    rw [hv,c.phi_lattice]

end Frame
end Prism
