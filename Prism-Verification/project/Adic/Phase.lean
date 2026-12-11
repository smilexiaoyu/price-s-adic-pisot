import Adic.Graph
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

theorem stabilizer {a : c.K} (ha : (c.o,a) ∈ c.Z) : a = 0 := by
  classical
  have h0 := c.first ha
  have hbase : c.g c.o = 0 := (c.g_orb 0).trans (empty_disp _ _)
  rw [hbase,map_zero,add_zero] at h0
  obtain ⟨C,hC⟩ := c.lengths
  let N := Fintype.card Letter * Fintype.card Letter * C + 1
  apply c.no_torsion a h0 (Nat.factorial_pos N)
  intro m
  obtain ⟨R,hr,hl,hu⟩ := hC m
  let f : Fin N → Tor Letter := fun k => k.val • a.val m
  have hn : ¬ Injective f := by
    intro hf
    let D := c.dictionary R
    choose x hx using fun u : D => u.property
    choose y hy using fun u : D => c.liftExists (x u)
    have hz (u : D) (k : ℕ) : (x u,y u + k • a) ∈ c.Z := by
      induction k with
      | zero => simpa using hy u
      | succ k ih => rw [succ_nsmul,← add_assoc]; exact c.addZ ih ha
    have he (p : D × Fin N) :
        (p.1.val,(y p.1).val m + f p.2 + c.phi (c.g (x p.1)) m) ∈ Set.range (c.table m R (C*R)) := by
      have e := c.record hl hu (hz p.1 p.2.val)
      rw [hx] at e
      exact e
    choose g hg using he
    have hi : Injective g := by
      rintro ⟨u,i⟩ ⟨v,j⟩ e
      have h := (hg (u,i)).symm.trans ((congrArg (c.table m R (C*R)) e).trans (hg (v,j)))
      have hv : u = v := Subtype.ext (congrArg Prod.fst h)
      subst v
      have h' : i = j := hf (add_left_cancel (add_right_cancel (congrArg Prod.snd h)))
      rw [h']
    have hle := Fintype.card_le_of_injective g hi
    simp only [code,Fintype.card_prod,Fintype.card_fin] at hle
    have he' : Fintype.card D * N ≤ (N-1)*R := by
      simpa only [N,Letter,Fintype.card_fin,Nat.add_sub_cancel,mul_assoc] using hle
    have hd : R < Fintype.card D := c.complexity R
    have hn' : N ≥ 1 := Nat.le_add_left _ _
    nlinarith [Nat.sub_add_cancel hn']
  obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp hn
  have ht (i j : Fin N) (hij : i < j) (he : f i = f j) :
      N.factorial • a.val m = 0 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show i.val ≤ j.val from hij.le)
    have hup : 0 < u := by omega
    change i.val • a.val m = j.val • a.val m at he
    rw [hu,add_smul] at he
    have hv : u • a.val m = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
    obtain ⟨q,hq⟩ := Nat.dvd_factorial hup (show u ≤ N by omega)
    rw [hq,mul_comm,mul_smul,hv,smul_zero]
  rcases lt_or_gt_of_ne hij with h|h
  · exact ht i j h he
  · exact ht j i h he.symm

theorem single {x : c.X} {u v : c.K} (hu : (x,u) ∈ c.Z) (hv : (x,v) ∈ c.Z) : u = v := by
  let a := v-u
  let S := c.Z ∩ (fun p : c.X × c.K => (p.1,p.2+a)) ⁻¹' c.Z
  have hs : IsClosed S := c.closed.inter (c.closed.preimage (continuous_fst.prodMk
    (continuous_snd.add continuous_const)))
  have hx : c.o ∈ Prod.fst '' S := by
    refine closure_minimal ?_ (hs.isCompact.image continuous_fst).isClosed
      (c.d.ok.minimal c.w 0 x c.o)
    rintro _ ⟨t,rfl⟩
    refine ⟨(_, _),⟨c.transport hu t,?_⟩,rfl⟩
    change (c.T^[t] x,u+t • c.stepK+a) ∈ c.Z
    rw [show u+t • c.stepK+a = v+t • c.stepK by unfold a; abel]
    exact c.transport hv t
  obtain ⟨⟨b,w⟩,⟨hw,ha⟩,hb⟩ := hx
  change b = c.o at hb
  subst b
  have hw' := c.stabilizer hw
  have ha' : w+a = 0 := c.stabilizer ha
  rw [hw',zero_add] at ha'
  exact (sub_eq_zero.mp ha').symm

def phase (x : c.X) : c.K := (c.liftExists x).choose
theorem graph (x : c.X) : (x,c.phase x) ∈ c.Z := (c.liftExists x).choose_spec
theorem phase_orb (t : ℕ) : c.phase (c.orb t) = t • c.stepK := c.single (c.graph _) (c.z_orb t)
theorem rotate (x : c.X) (t : ℕ) : c.phase (c.T^[t] x) = c.phase x + t • c.stepK :=
  c.single (c.graph _) (c.transport (c.graph x) t)

theorem con : Continuous c.phase := by
  apply continuous_iff_isClosed.mpr
  intro U hU
  have he : c.phase ⁻¹' U = Prod.fst '' (c.Z ∩ Prod.snd ⁻¹' U) := by
    ext x
    constructor
    · intro hx; exact ⟨_,⟨c.graph x,hx⟩,rfl⟩
    · rintro ⟨⟨x,u⟩,⟨hu,h⟩,rfl⟩
      change c.phase x ∈ U
      rwa [c.single (c.graph x) hu]
  rw [he]
  exact ((c.closed.inter (hU.preimage continuous_snd)).isCompact.image continuous_fst).isClosed

theorem onto : Surjective c.phase := by
  intro y
  refine closure_minimal ?_ (isCompact_range c.con).isClosed (c.rot_dense y)
  rintro _ ⟨t,rfl⟩
  exact ⟨_,c.phase_orb t⟩

end Frame
end Prism
