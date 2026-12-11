import Adic.Offsets
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

abbrev sym (x : c.X) (t : ℕ) := x.val (t:ℤ)

theorem sym_apply (x : c.X) (a b : ℕ) : c.sym (c.T^[a] x) b = c.sym x (a+b) := by
  unfold sym T
  rw [shift_iterate]
  change x.val ((b:ℤ)+a) = _
  rw [Nat.cast_add,add_comm]

theorem pairs [Nat.AtLeastTwo AlphabetSize.card] :
    ∃ C : ℕ, 1 < C ∧ ∀ R : ℕ, 0 < R → ∀ x z, c.phase x = c.phase z →
      ∃ j < C, ∀ t < R, c.sym x (j*R+t) = c.sym z (j*R+t) := by
  obtain ⟨C,hC,h⟩ := c.matching
  refine ⟨C,hC,fun R hR x z hx => ?_⟩
  obtain ⟨m,hm⟩ := h R hR
  obtain ⟨S,hS,hs⟩ := c.sample m (C*R) (c.phase z)
  have he (x z : c.X) (s l : ℕ) (ha : s ∈ S) (hb : l ∈ S) (hle : s ≤ l)
      (hx : c.seg (C*R) (c.orb s) = c.seg (C*R) x)
      (hz : c.seg (C*R) (c.orb l) = c.seg (C*R) z) :
      ∃ j < C, ∀ t < R, c.sym x (j*R+t) = c.sym z (j*R+t) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨j,hj,hj'⟩ := hm k (hs s ha k hb) _ ((c.orb s).property 0 (k+C*R)) (by simp)
    refine ⟨j,hj,fun t ht => ?_⟩
    have hi : j*R+t < C*R := by
      have := Nat.mul_le_mul_right R hj
      rw [Nat.succ_mul] at this
      omega
    have eq := hj' t ht
    rw [window_at _ _ _ _ (by omega : j*R+t < k+C*R),
        window_at _ _ _ _ (by omega : j*R+t+k < k+C*R),zero_add,zero_add] at eq
    have h1 := congrFun hx ⟨_,hi⟩
    have h2 := congrFun hz ⟨_,hi⟩
    change c.sym (c.orb s) (j*R+t) = c.sym x _ at h1
    change c.sym (c.orb (s+k)) (j*R+t) = c.sym z _ at h2
    rw [← h1,← h2,orb,orb,sym_apply,sym_apply]
    have hv : c.sym (c.orb s) (j*R+t) = c.sym (c.orb s) (j*R+t+k) := Option.some.inj eq
    rw [orb,sym_apply,sym_apply] at hv
    rwa [show s+k+(j*R+t)=s+(j*R+t+k) by omega]
  obtain ⟨s,ha,hx'⟩ := hS x hx
  obtain ⟨l,hb,hz'⟩ := hS z rfl
  rcases le_total s l with h|h
  · exact he x z s l ha hb h hx' hz'
  obtain ⟨j,hj,hj'⟩ := he z x l s hb ha h hz' hx'
  exact ⟨j,hj,fun t ht => (hj' _ ht).symm⟩

def mismatch (x z : c.X) (t : ℕ) : ℝ := if c.sym x t = c.sym z t then 0 else 1

theorem sparse [Nat.AtLeastTwo AlphabetSize.card] (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℕ, 0 < R ∧ ∀ x z, c.phase x = c.phase z →
      (∑ t ∈ Finset.range R, c.mismatch x z t) ≤ R * ε := by
  obtain ⟨C,hC,h⟩ := c.pairs
  have hc : (1:ℝ) < C := by exact_mod_cast hC
  let q := ((C:ℝ)-1)/C
  have hq : 0 < q := div_pos (by linarith) (by linarith)
  have hl : q < 1 := (div_lt_one (by linarith : (0:ℝ) < C)).mpr (by linarith)
  have step (m : ℕ) : ∃ R : ℕ, 0 < R ∧ ∀ x z, c.phase x = c.phase z →
      (∑ t ∈ Finset.range R, c.mismatch x z t) ≤ R * q ^ m := by
    induction m with
    | zero =>
      refine ⟨1,one_pos,fun x z _ => ?_⟩
      by_cases he : c.sym x 0 = c.sym z 0 <;> simp [mismatch,he]
    | succ m ih =>
      obtain ⟨R,hR,hr⟩ := ih
      refine ⟨C*R,Nat.mul_pos (by omega) hR, fun x z hx => ?_⟩
      obtain ⟨j,hj,hj'⟩ := h R hR x z hx
      let U i := ∑ t ∈ Finset.range R, c.mismatch x z (i*R+t)
      have hz : U j = 0 := by
        apply sum_eq_zero
        intro t ht
        simp [mismatch,hj' t (Finset.mem_range.mp ht)]
      have hu (i : ℕ) : U i ≤ R*q^m := by
        simpa only [U,mismatch,sym_apply] using hr (c.T^[i*R] x) (c.T^[i*R] z)
          (by rw [rotate,rotate,hx])
      rw [Nonunit.blocks]
      change ∑ i ∈ Finset.range C, U i ≤ _
      rw [← sum_erase_add _ _ (Finset.mem_range.mpr hj),hz,add_zero]
      refine (sum_le_card_nsmul _ U _ (fun i _ => hu i)).trans ?_
      rw [card_erase_of_mem (Finset.mem_range.mpr hj),card_range,nsmul_eq_mul,
        Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,pow_succ]
      unfold q
      have hc0 : (0:ℝ) < C := by linarith
      apply le_of_eq
      field_simp
  obtain ⟨m,hm⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hl).eventually_le_const hε).exists
  obtain ⟨R,hR,hr⟩ := step m
  exact ⟨R,hR,fun x z h => (hr x z h).trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))⟩

end Frame
end Prism
