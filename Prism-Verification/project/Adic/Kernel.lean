import Adic.Padic
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

variable (p : Prime F)

theorem leftover (m : ℕ) (y : c.D)
    (h : c.residue m (c.coord p y).val = 0) :
    ∃ b : ℕ, p.val.Coprime b ∧ b • c.residue m y = 0 := by
  let f := c.splitPrimes y
  let s := univ.erase p
  choose k hk using fun i => (f i).property m
  let a (i : Prime F) := i.val ^ k i
  let b := ∏ i ∈ s, a i
  refine ⟨b,Nat.coprime_prod_right_iff.mpr (fun i hi => ?_),?_⟩
  · have hn := (Nat.coprime_primes (Nat.mem_primeFactors.mp p.property).1
      (Nat.mem_primeFactors.mp i.property).1).mpr (show p.val ≠ i.val from
        fun e => (mem_erase.mp hi).1 (Subtype.ext e.symm))
    exact hn.pow_right _
  · have he : y = ∑ i, (f i).val := (c.splitPrimes.symm_apply_apply y).symm
    rw [he,map_sum,← sum_erase_add _ _ (mem_univ p)]
    have hp : c.residue m (f p).val = 0 := h
    rw [hp,add_zero,Finset.smul_sum]
    apply sum_eq_zero
    intro i hi
    obtain ⟨q,hq⟩ := dvd_prod_of_mem a hi
    change b = _ at hq
    rw [hq,mul_comm,mul_smul,show a i • c.residue m (f i).val = 0 from hk i,smul_zero]

def localMap (F : Family Letter I) (p : Prime F) (m : ℕ) :=
  ((F.matrix ^ m).map (Int.castRingHom ℤ_[p.val])).toLin'

theorem local_con (m : ℕ) : Continuous (localMap F p m) := by
  change Continuous (fun v : Local p => ((F.matrix ^ m).map (Int.castRingHom ℤ_[p.val])) *ᵥ v)
  unfold mulVec dotProduct
  fun_prop

theorem local_int (m : ℕ) (z : Population) :
    localMap F p m (emb p z) = emb p (F.matrix ^ m *ᵥ z) := by
  change ((F.matrix ^ m).map (Int.castRingHom ℤ_[p.val])) *ᵥ _ = _
  funext i
  simp [mulVec,dotProduct,emb]

theorem local_zero (m : ℕ) (z : Population) (h : c.digit p m (c.channel p z) = 0) :
    emb p z ∈ Set.range (localMap F p m) := by
  obtain ⟨b,hb,he⟩ := c.leftover p m (c.integer z) h
  have hu : IsUnit (b : ℤ_[p.val]) := by
    rw [← not_not (a := IsUnit _),PadicInt.not_isUnit_iff,← Int.cast_natCast,
      PadicInt.norm_int_lt_one_iff_dvd,Int.natCast_dvd_natCast]
    exact fun hd => ((Nat.mem_primeFactors.mp p.property).1.coprime_iff_not_dvd.mp hb) hd
  have hv : c.phi (castZ (b • z)) m = c.phi (castZ 0) m := by
    change c.residue m (c.integer (b • z)) = c.residue m (c.integer 0)
    rw [map_nsmul,map_nsmul,he,map_zero,map_zero]
  obtain ⟨w,hw⟩ := (c.remainder _ _ m).mp hv
  rw [sub_zero] at hw
  refine ⟨(↑hu.unit⁻¹ : ℤ_[p.val]) • emb p w,?_⟩
  rw [map_smul,local_int,← hw,map_nsmul,← Nat.cast_smul_eq_nsmul ℤ_[p.val],smul_smul]
  simp

theorem stage_kernel (m : ℕ) (v : Local p) :
    c.digit p m (c.padic p v) = 0 ↔ v ∈ Set.range (localMap F p m) := by
  let g : Local p → Tor Letter := (c.digit p m) ∘ (c.padic p)
  have hg : Continuous g := (c.digit_con p m).comp (c.padic_con p)
  constructor
  · let U := Set.range (localMap F p m)
    have hu : IsClosed U := (isCompact_range (local_con p m)).isClosed
    have hf : (Set.range g).Finite := (c.bounded m).subset (by
      rintro _ ⟨x,rfl⟩; exact ⟨(c.padic p x).val,rfl⟩)
    have hs : IsClosed {x | g x ≠ 0} := by
      have e : {x | g x ≠ 0} = g ⁻¹' (Set.range g \ {0}) :=
        Set.ext fun x => ⟨fun h => ⟨Set.mem_range_self x,h⟩,fun h => h.2⟩
      rw [e]
      exact (hf.sdiff (t := {0})).isClosed.preimage hg
    have he : v ∈ {x | g x ≠ 0} ∪ U := by
      refine closure_minimal ?_ (hs.union hu) (emb_dense p v)
      rintro _ ⟨z,rfl⟩
      by_cases hz : g (emb p z) = 0
      · unfold g at hz
        rw [Function.comp_apply,c.padic_int] at hz
        exact Or.inr (c.local_zero p m z hz)
      exact Or.inl hz
    intro h
    exact he.resolve_left (fun hn => hn h)
  · rintro ⟨w,rfl⟩
    change w ∈ {x | g (localMap F p m x) = 0}
    refine closure_minimal ?_ (isClosed_eq (hg.comp (local_con p m)) continuous_const) (emb_dense p w)
    rintro _ ⟨z,rfl⟩
    change c.digit p m (c.padic p (localMap F p m (emb p z))) = 0
    rw [local_int,c.padic_int]
    exact c.proj_vanish p m (c.phi_lattice m z)

theorem kernel_exact (v : Local p) :
    c.padic p v = 0 ↔ ∀ m : ℕ, ∃ w : Local p, localMap F p m w = v := by
  constructor
  · intro h m
    exact (c.stage_kernel p m v).mp (by rw [h,map_zero])
  · intro h
    exact Subtype.ext (Subtype.ext (Subtype.ext (funext fun m => (c.stage_kernel p m v).mpr (h m))))

end Frame
end Prism
