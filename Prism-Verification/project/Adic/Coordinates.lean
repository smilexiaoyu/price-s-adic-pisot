import Adic.Theorem
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

abbrev LocalProduct (F : Family Letter I) := (p : Prime F) → Local p

def assemble : LocalProduct F →+ c.D where
  toFun u := c.join (fun p => c.padic p (u p))
  map_zero' := by simp; exact map_zero c.join
  map_add' x y := by
    change c.join (fun p => c.padic p (x p + y p)) = _
    simp only [map_add]
    exact map_add c.join (fun p => c.padic p (x p)) (fun p => c.padic p (y p))

theorem assemble_con : Continuous c.assemble :=
  c.join_con.comp (continuous_pi fun p => (c.padic_con p).comp (continuous_apply p))

theorem assemble_onto : Surjective c.assemble := by
  intro y
  obtain ⟨u,rfl⟩ := c.join_surj y
  choose f hf using fun p => c.padic_onto p (u p)
  exact ⟨f,congrArg c.join (funext hf)⟩

def diagonal (F : Family Letter I) (z : Population) : LocalProduct F := fun p => emb p z

theorem assemble_diag (z : Population) : c.assemble (diagonal F z) = c.integer z := by
  change c.join (fun p => c.padic p (emb p z)) = _
  simp only [padic_int]
  exact c.splitPrimes.symm_apply_apply (c.integer z)

theorem assemble_zero (u : LocalProduct F) : c.assemble u = 0 ↔
    ∀ (p : Prime F) (m : ℕ), ∃ w, localMap F p m w = u p := by
  have he : c.assemble u = 0 ↔ (fun p => c.padic p (u p)) = 0 := by
    constructor
    · intro h
      exact c.join_inj (h.trans (map_zero c.join).symm)
    intro h
    change c.join (fun p => c.padic p (u p)) = _
    rw [h,map_zero]
  rw [he,funext_iff]
  exact forall_congr' fun p => c.kernel_exact p _

abbrev Raw (F : Family Letter I) := H n × LocalProduct F

def reduceLocal : Raw F →+ c.E where
  toFun x := (x.1,c.assemble x.2)
  map_zero' := by simp
  map_add' _ _ := by simp

theorem reduced_con : Continuous c.reduceLocal := continuous_fst.prodMk
  (c.assemble_con.comp continuous_snd)
theorem reduced_onto : Surjective c.reduceLocal := by
  rintro ⟨v,a⟩; obtain ⟨u,rfl⟩ := c.assemble_onto a; exact ⟨(v,u),rfl⟩

def rawPhase := c.q.comp c.reduceLocal
theorem raw_con : Continuous c.rawPhase := c.q_con.comp c.reduced_con
theorem raw_onto : Surjective c.rawPhase := c.q_onto.comp c.reduced_onto

theorem raw_lattice (e : Raw F) : c.rawPhase e = 0 ↔
    ∃ z : Population, (∑ i, z i) = 0 ∧ e.1.val = castZ z ∧
      ∀ (p : Prime F) (m : ℕ), ∃ w, localMap F p m w = e.2 p - emb p z := by
  rw [rawPhase,AddMonoidHom.comp_apply,c.lattice]
  refine exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => ?_
  have he : c.assemble e.2 = c.integer z ↔
      ∀ (p : Prime F) (m : ℕ), ∃ w, localMap F p m w = e.2 p - emb p z := by
    rw [← c.assemble_diag,← sub_eq_zero,← map_sub,c.assemble_zero]
    rfl
  exact Iff.trans ⟨fun h => Subtype.ext (Subtype.ext h),fun h =>
    congrArg (fun x : c.D => x.val.val) h⟩ he

theorem raw_prefix (t : ℕ) : c.reduceLocal ((c.draw (c.orb t)).1,
    Prism.Frame.diagonal F (population (c.pref t))) = c.draw (c.orb t) := by
  refine Prod.ext rfl ?_
  change c.assemble _ = _
  rw [c.assemble_diag]
  exact Subtype.ext (Subtype.ext (c.draw_prefix t).2.symm)

theorem raw_step (i : Letter) :
    c.rawPhase ((c.move i).1,Prism.Frame.diagonal F (population [i])) = c.stepK := by
  change (c.assemble (Prism.Frame.diagonal F (population [i]))).val - c.lin (c.move i).1 = c.stepK
  rw [c.assemble_diag]
  apply Subtype.ext
  change c.phi (castZ (population [i])) - c.phi (castZ (population [i]) - c.d.f) = c.phi c.d.f
  rw [map_sub,sub_sub_cancel]

theorem local_quotient (p : Prime F) : IsQuotientMap (c.padic p) :=
  (c.padic_con p).isClosedMap.isQuotientMap (c.padic_con p) (c.padic_onto p)

theorem local_product_quotient : IsQuotientMap c.assemble :=
  c.assemble_con.isClosedMap.isQuotientMap c.assemble_con c.assemble_onto

structure Explicit : Prop extends c.Result where
  local_space : ∀ p, IsQuotientMap (c.padic p)
  product_space : IsQuotientMap c.assemble
  projection : Continuous c.rawPhase ∧ Surjective c.rawPhase
  projection_kernel : ∀ e : Raw F, c.rawPhase e = 0 ↔
    ∃ z : Population, (∑ i, z i) = 0 ∧ e.1.val = castZ z ∧
      ∀ (p : Prime F) (m : ℕ), ∃ w, localMap F p m w = e.2 p - emb p z
  integer_prefix : ∀ t, c.reduceLocal ((c.draw (c.orb t)).1,
    Prism.Frame.diagonal F (population (c.pref t))) = c.draw (c.orb t)
  step : ∀ i, c.rawPhase ((c.move i).1,Prism.Frame.diagonal F (population [i])) = c.stepK

theorem explicit (h : c.Result) : c.Explicit where
  toResult := h
  local_space := c.local_quotient
  product_space := c.local_product_quotient
  projection := ⟨c.raw_con,c.raw_onto⟩
  projection_kernel := c.raw_lattice
  integer_prefix := c.raw_prefix
  step := c.raw_step

end Frame
end Prism

namespace Prism
variable {d : ℕ}

theorem explicit_real_padic (hd : 2 ≤ d) (σ : Price.Directive.Seq (Fin d))
    (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ k, Price.Directive.incidence (σ k) = M)
    (hp : Primitive M) (hi : IrreduciblePisot M) :
    let _ : AlphabetSize d := ⟨by omega⟩
    ∃ c : Frame (familyOf σ M hM), (familyOf σ M hM).directive c.w = σ ∧ c.Explicit := by
  let _ : AlphabetSize d := ⟨by omega⟩
  obtain ⟨c,hw,hr⟩ := all_directives hd σ M hM hp hi
  exact ⟨c,hw,c.explicit hr⟩
end Prism

