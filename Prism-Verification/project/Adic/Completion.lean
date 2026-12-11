import Adic.Product
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

theorem int_mem (z : Population) : c.phi (castZ z) ∈ c.K := by
  let k := ∑ i, z i
  let v := castZ z - k • c.d.f
  have hv : ∑ i, v i = 0 := by
    simp only [v,Pi.sub_apply,Pi.smul_apply,sum_sub_distrib,← Finset.smul_sum,c.d.norm]
    simp only [castZ,← Int.cast_sum,zsmul_eq_mul,mul_one,k,sub_self]
  have he := c.plane v hv
  unfold v at he
  rw [map_sub,map_zsmul] at he
  have ha : c.phi c.d.f ∈ c.K := c.stepK.property
  simpa only [sub_add_cancel] using c.K.add_mem he (c.K.zsmul_mem ha k)

def integer : Population →+ c.D where
  toFun z := ⟨⟨c.phi (castZ z),c.int_mem z⟩,by
    change c.phi (castZ z) 0 = 0
    rw [phi_zero]
    exact (red_zero _).mpr ⟨z,rfl⟩⟩
  map_zero' := by
    apply Subtype.ext;apply Subtype.ext
    change c.phi (castZ 0) = 0
    rw [show castZ (0 : Population) = 0 by funext i; simp [castZ], map_zero]
  map_add' x y := by
    apply Subtype.ext;apply Subtype.ext
    change c.phi (castZ (x+y)) = c.phi (castZ x) + c.phi (castZ y)
    rw [show castZ (x+y) = castZ x + castZ y by funext i; simp [castZ], map_add]

theorem digits (u : Tower Letter) (h0 : u 0 = 0)
    (h : ∀ m k, act (F.matrix^k) (u (m+k)) = u m) (m : ℕ) :
    ∃ z, c.residue m (c.integer z) = u m := by
  obtain ⟨v,hv⟩ := red_surj (u m)
  have he := h 0 m
  rw [zero_add,← hv,act_red,h0] at he
  obtain ⟨z,hz⟩ := (red_zero _).mp he
  refine ⟨z,?_⟩
  change red ((Rmat (F.matrix ^ m))⁻¹ *ᵥ castZ z) = _
  rw [hz,mulVec_mulVec,Matrix.nonsing_inv_mul _ (c.unit m),one_mulVec,hv]

theorem complete (u : Tower Letter) (h0 : u 0 = 0)
    (h : ∀ m k, act (F.matrix^k) (u (m+k)) = u m) :
    ∃! y : c.D, ∀ m, c.residue m y = u m := by
  let U (m : ℕ) := {y : c.D | c.residue m y = u m}
  have hc (m) : IsClosed (U m) := isClosed_eq (c.res_con m) continuous_const
  have he (m) : (U m).Nonempty := by
    obtain ⟨z,hz⟩ := c.digits u h0 h m
    exact ⟨_,hz⟩
  have hd (m) : U (m+1) ⊆ U m := by
    intro y hy
    change c.residue m y = u m
    rw [← c.res_down,show c.residue (m+1) y = u (m+1) from hy]
    simpa using h m 1
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed U
    hd he (hc 0).isCompact hc
  refine ⟨y,mem_iInter.mp hy,fun z hz => ?_⟩
  exact Subtype.ext (Subtype.ext (funext fun m => (hz m).trans
    (show c.residue m y = u m from mem_iInter.mp hy m).symm))

theorem proj_sum (u : c.Components) (m : ℕ) (hu : c.residue m (c.join u) = 0) :
    ∀ p, c.residue m (u p).val = 0 := by
  choose k hk using fun q => (u q).property m
  change c.residue m (∑ q, (u q).val) = 0 at hu
  rw [map_sum] at hu
  exact separate (fun q => q.val ^ k q) (copowers k) (fun q => c.residue m (u q).val) hk hu

def coord (p : Prime F) : c.D →+ (c.primary p.val) where
  toFun y := c.splitPrimes y p
  map_zero' := by
    have he : c.splitPrimes 0 = 0 := c.join_inj ((c.splitPrimes.symm_apply_apply 0).trans (map_zero c.join).symm)
    rw [he]; rfl
  map_add' x y := by
    have he : c.splitPrimes (x+y) = c.splitPrimes x + c.splitPrimes y := by
      apply c.join_inj
      rw [map_add c.join]
      exact (c.splitPrimes.symm_apply_apply _).trans
        (congrArg₂ (· + ·) (c.splitPrimes.symm_apply_apply x) (c.splitPrimes.symm_apply_apply y)).symm
    rw [he];rfl

theorem proj_vanish (p : Prime F) (m : ℕ) {y : c.D} (h : c.residue m y = 0) :
    c.residue m (c.coord p y).val = 0 := by
  apply c.proj_sum (c.splitPrimes y) m _ p
  change c.residue m (c.splitPrimes.symm (c.splitPrimes y)) = 0
  rwa [Homeomorph.symm_apply_apply]

end Frame
end Prism
