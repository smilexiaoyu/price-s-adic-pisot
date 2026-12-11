import Adic.Primary
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

abbrev Components := (p : Prime F) → c.primary p.val

def join : c.Components →+ c.D where
  toFun u := ∑ p, (u p).val
  map_zero' := by simp
  map_add' u v := by simp [sum_add_distrib]

theorem join_con : Continuous c.join := by
  change Continuous (fun u : c.Components => ∑ p, (u p).val)
  exact continuous_finsetSum _ fun p _ => continuous_subtype_val.comp (continuous_apply p)

theorem copowers (k : Prime F → ℕ) : Pairwise fun p q => (p.val ^ k p).Coprime (q.val ^ k q) := by
  intro p q hpq
  have hu := (Nat.mem_primeFactors.mp p.property).1
  have hv := (Nat.mem_primeFactors.mp q.property).1
  exact ((Nat.coprime_primes hu hv).mpr (fun h => hpq (Subtype.ext h))).pow _ _

theorem join_inj : Injective c.join := by
  suffices ∀ u, c.join u = 0 → u = 0 by
    intro u v h
    apply sub_eq_zero.mp
    apply this
    rw [map_sub,h,sub_self]
  intro u hu
  funext p
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext m
  choose k hk using fun q => (u q).property m
  have he := congrArg (c.residue m) hu
  change c.residue m (∑ q, (u q).val) = c.residue m 0 at he
  rw [map_sum,map_zero] at he
  exact separate (fun q => q.val ^ k q) (copowers k) (fun q => c.residue m (u q).val) hk he p

theorem join_surj : Surjective c.join := by
  intro y
  let U (m : ℕ) : Set (Prime F → c.D) := {u |
    (∑ p, c.residue m (u p)) = c.residue m y ∧
    ∀ p, ∃ k : ℕ, p.val^k • c.residue m (u p) = 0}
  have hc (m) : IsClosed (U m) := by
    unfold U
    rw [Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_eq (continuous_finsetSum _ (fun p _ =>
      (c.res_con m).comp (continuous_apply p))) continuous_const).inter
      (isClosed_iInter fun p => (c.primary_closed m p.val).preimage (continuous_apply p : Continuous fun u : Prime F → c.D => u p))
  have hd (m) : U (m+1) ⊆ U m := by
    intro u h
    constructor
    · have e := congrArg (act F.matrix) h.1
      simpa only [map_sum,c.res_down] using e
    · intro p
      obtain ⟨k,hk⟩ := h.2 p
      refine ⟨k,?_⟩
      simpa only [map_nsmul,c.res_down,map_zero] using congrArg (act F.matrix) hk
  have he (m) : (U m).Nonempty := by
    let d := modulus F
    let k (p : Prime F) := d.factorization p.val * m
    have hprod : (∏ p : Prime F, p.val ^ k p) = d ^ m := by
      have hn : d ≠ 0 := Int.natAbs_ne_zero.mpr c.d.ok.nonsingular
      simp only [k,pow_mul,Finset.prod_pow]
      congr 1
      exact (Finset.prod_subtype d.primeFactors (p := fun p => p ∈ d.primeFactors)
        (fun _ => Iff.rfl) (fun p => p ^ d.factorization p)).symm.trans
          (Nat.prod_primeFactors_pow_factorization hn).symm
    obtain ⟨u,hu,hw⟩ := decompose (c.residue m) (fun p : Prime F => p.val ^ k p)
      (copowers k) univ y (by rw [hprod];exact c.killed m y)
    exact ⟨u,hu,fun p => ⟨k p, hw p (mem_univ _)⟩⟩
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed U
    hd he (hc 0).isCompact hc
  refine ⟨fun p => ⟨u p,fun m => (mem_iInter.mp hu m).2 p⟩,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext m
  change c.residue m (∑ p, u p) = c.residue m y
  rw [map_sum]
  exact (mem_iInter.mp hu m).1

def splitPrimes : c.D ≃ₜ c.Components :=
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨c.join_inj,c.join_surj⟩) c.join_con).symm

def realPadic : c.E ≃ₜ (H n × c.Components) :=
  (Homeomorph.refl _).prodCongr c.splitPrimes

end Frame
end Prism
