import Adic.Space
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

section CRT
variable {J G L : Type*} [AddCommGroup G] [AddCommGroup L] [DecidableEq J]

theorem bezout {a b : ℕ} (h : a.Coprime b) (x : G) :
    ∃ u v : ℤ, x = u • (a • x) + v • (b • x) := by
  obtain ⟨u,v,he⟩ := h.isCoprime
  refine ⟨u,v,?_⟩
  simpa only [add_smul,mul_smul,natCast_zsmul,one_smul] using
    (congrArg (fun k : ℤ => k • x) he).symm

theorem decompose (π : G →+ L) (a : J → ℕ)
    (hc : Pairwise fun i j => (a i).Coprime (a j)) (s : Finset J)
    (x : G) (hx : (∏ i ∈ s, a i) • π x = 0) :
    ∃ f : J → G, (∑ i ∈ s, π (f i)) = π x ∧ ∀ i ∈ s, a i • π (f i) = 0 := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨fun _ => 0,by simpa using (show π x = 0 by simpa using hx).symm,by simp⟩
  | @insert i s hi ih =>
    let b := ∏ j ∈ s, a j
    have hb : (a i).Coprime b := Nat.coprime_prod_right_iff.mpr fun j hj =>
      hc (by rintro rfl; contradiction)
    obtain ⟨u,v,he⟩ := bezout hb x
    rw [prod_insert hi,mul_smul] at hx
    have h1 : b • π (u • (a i • x)) = 0 := by
      rw [map_zsmul,map_nsmul,smul_comm b u,smul_comm b (a i),hx,smul_zero]
    have h2 : a i • π (v • (b • x)) = 0 := by
      rw [map_zsmul,map_nsmul,smul_comm (a i) v,hx,smul_zero]
    obtain ⟨f,hf,hf'⟩ := ih _ h1
    refine ⟨fun j => if j = i then v • (b • x) else f j,?_,?_⟩
    · simp only [sum_insert hi,↓reduceIte]
      have e : ∑ j ∈ s, π (if j = i then v • (b • x) else f j) = ∑ j ∈ s, π (f j) :=
        sum_congr rfl fun j hj => by rw [ite_eq_right (show j ≠ i by rintro rfl; contradiction)]
      rw [e,hf,add_comm,← map_add,← he]
    · intro j hj
      rcases mem_insert.mp hj with h|h
      · subst j; simpa using h2
      · simpa only [ite_eq_right (show j ≠ i by rintro rfl; contradiction)] using hf' j h

theorem separate [Fintype J] (a : J → ℕ)
    (hc : Pairwise fun i j => (a i).Coprime (a j)) (f : J → L)
    (hf : ∀ i, a i • f i = 0) (hs : ∑ i, f i = 0) (i : J) : f i = 0 := by
  let s := univ.erase i
  let b := ∏ j ∈ s, a j
  have hb : (a i).Coprime b := Nat.coprime_prod_right_iff.mpr fun j hj =>
    hc (mem_erase.mp hj).1.symm
  have hu : b • (∑ j ∈ s, f j) = 0 := by
    rw [Finset.smul_sum]
    apply sum_eq_zero
    intro j hj
    obtain ⟨q,hq⟩ := dvd_prod_of_mem a hj
    change b = _ at hq
    rw [hq,mul_comm,mul_smul,hf,smul_zero]
  rw [← sum_erase_add _ _ (mem_univ i)] at hs
  have hz : b • f i = 0 := by
    rw [eq_neg_of_add_eq_zero_right hs,smul_neg,hu,neg_zero]
  obtain ⟨u,v,he⟩ := bezout hb (f i)
  simpa only [hf,hz,smul_zero,add_zero] using he
end CRT

namespace Frame
variable (c : Frame F)
abbrev modulus (F : Family Letter I) := F.matrix.det.natAbs
abbrev Prime (F : Family Letter I) := ↥(modulus F).primeFactors

def residue (m : ℕ) : c.D →+ Tor Letter where
  toFun y := y.val.val m
  map_zero' := rfl
  map_add' _ _ := rfl

theorem res_con (m : ℕ) : Continuous (c.residue m) :=
  (continuous_apply m).comp (continuous_subtype_val.comp continuous_subtype_val)
theorem res_down (y : c.D) (m : ℕ) : act F.matrix (c.residue (m+1) y) = c.residue m y := by
  have h := c.down y.val m 1
  rw [pow_one] at h
  exact h

theorem killed (m : ℕ) (y : c.D) : modulus F ^ m • c.residue m y = 0 := by
  have he := annihilate (F := F) (u := y.val.val) (c.down y.val) y.property m
  unfold modulus
  rw [← Int.natAbs_pow,← natCast_zsmul]
  rw [Int.natCast_natAbs]
  rcases le_total 0 (F.matrix.det ^ m) with h|h
  · rw [abs_of_nonneg h];exact he
  · rw [abs_of_nonpos h,neg_smul];exact neg_eq_zero.mpr he

theorem bounded (m : ℕ) : (Set.range (c.residue m)).Finite := by
  have hn : 0 < modulus F ^ m := pow_pos (Int.natAbs_pos.mpr c.d.ok.nonsingular) _
  refine (Set.Finite.pi (fun _ : Letter => AddCircle.finite_torsion (1:ℝ) hn)).subset ?_
  rintro _ ⟨y,rfl⟩ i _
  exact congrFun (c.killed m y) i

def primary (p : ℕ) : AddSubgroup c.D where
  carrier := {y | ∀ m, ∃ k : ℕ, p^k • c.residue m y = 0}
  zero_mem' := fun _ => ⟨0,by simp⟩
  add_mem' := by
    intro x y hx hy m
    obtain ⟨i,hi⟩ := hx m
    obtain ⟨j,hj⟩ := hy m
    refine ⟨i+j,?_⟩
    rw [map_add,smul_add,pow_add,mul_smul,mul_smul,smul_comm (p^i) (p^j) (c.residue m x),hj,smul_zero,hi,smul_zero,add_zero]
  neg_mem' := by
    intro x hx m
    obtain ⟨i,hi⟩ := hx m
    exact ⟨i,by rw [map_neg,smul_neg,hi,neg_zero]⟩

theorem primary_closed (m p : ℕ) :
    IsClosed {y : c.D | ∃ k : ℕ, p^k • c.residue m y = 0} := by
  let U := Set.range (c.residue m) ∩ {u | ∃ k : ℕ, p^k • u = 0}
  have he : {y : c.D | ∃ k : ℕ, p^k • c.residue m y = 0} = c.residue m ⁻¹' U :=
    Set.ext fun y => ⟨fun h => ⟨Set.mem_range_self y,h⟩,fun h => h.2⟩
  rw [he]
  exact ((c.bounded m).subset (show U ⊆ _ from inter_subset_left)).isClosed.preimage (c.res_con m)

instance (p : ℕ) : CompactSpace (c.primary p) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  change IsClosed {y : c.D | ∀ m, ∃ k : ℕ, p^k • c.residue m y = 0}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun m => c.primary_closed m p

end Frame
end Prism
