import Powers.Placement
import Nonunit.Systems

open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open Nonunit (Gaps)
open scoped Topology
noncomputable section
namespace Powers
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Bank Letter I}

open Price.Directive
namespace Frame
variable (d : Frame F)

/-- The level l may depend on w, while C does not. -/
theorem scales (N : ℕ) :
    ∃ C : ℕ, 1 < C ∧ ∀ R : ℕ, 0 < R → ∀ w : ℕ → I, ∃ l : ℕ,
      (∀ i, 2 * R ≤ (B F w 0 l i).length) ∧
      ∀ p, F.E w l p ≤ N →
        2 * (d.data.β ^ F.E w 0 (l+p) * d.data.L + d.data.L * d.data.D + 2) ≤ ((C*R : ℕ) : ℝ) * d.data.ρ := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ d.data.ℓ univ_nonempty
  let K := 2*d.data.L / d.data.ℓ a
  have hK : 1 ≤ K := (le_div_iff₀ (d.data.pos a)).mpr (by linarith [d.data.upper a,d.data.Lpos])
  let J := 2 * (K * d.data.β ^ (F.Q+N) * d.data.L + d.data.L * d.data.D + 2)
  obtain ⟨c,hc⟩ := exists_nat_gt (J / d.data.ρ)
  have hc' : J ≤ ((c+2 : ℕ) : ℝ) * d.data.ρ := by
    push_cast
    linarith [(div_lt_iff₀ d.data.rho_pos).mp hc,d.data.rho_pos]
  refine ⟨c+2,by omega,fun R hR w => ?_⟩
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hr hK) d.data.hb
  obtain ⟨l,hl,hu⟩ := F.cross w 0 m
  refine ⟨l,fun i => ?_,fun p hp => ?_⟩
  · have e := d.data.height_le (B F w 0 l i)
    rw [d.size] at e
    have he := mul_le_mul_of_nonneg_left (ha i (mem_univ _)) (pow_pos d.data.bpos (F.E w 0 l)).le
    have hm'' := (div_lt_iff₀ (d.data.pos a)).mp (show (R:ℝ)*(2*d.data.L)/d.data.ℓ a < d.data.β ^ F.E w 0 l by
      rw [mul_div_assoc]; exact hm'.trans_le (pow_le_pow_right₀ d.data.hb.le hl))
    have h : 2 * (R:ℝ) ≤ (B F w 0 l i).length :=
      (mul_le_mul_iff_left₀ d.data.Lpos).mp (by linarith)
    exact_mod_cast h
  · have he : F.E w 0 (l+p) ≤ m+(F.Q+N) := by
      rw [F.add,Nat.zero_add]
      omega
    have f := pow_le_pow_right₀ d.data.hb.le he
    rw [pow_add] at f
    have e := mul_le_mul_of_nonneg_right hm (pow_pos d.data.bpos (F.Q+N)).le
    have g := mul_le_mul_of_nonneg_right (f.trans e) d.data.Lpos.le
    have i := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α := ℝ) R)
    unfold J at i
    rw [Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right hr (mul_nonneg d.data.Lpos.le d.data.hd)]

private theorem extract {U V : Word} {k C R : ℕ} (hR : 0 < R)
    (hu : V <:+: U) (hlen : k+C*R ≤ V.length)
    (hsub : ∀ b, b+k+C*R ≤ U.length → ∃ (a x y r s : Word),
      U = x ++ (a ++ r) ∧ U = y ++ (a ++ s) ∧ y.length = x.length + k ∧
      b ≤ x.length ∧ x.length+a.length ≤ b+C*R ∧ 2*R ≤ a.length) :
    ∃ j < C, ∀ t < R, V[j*R+t]? = V[j*R+t+k]? := by
  obtain ⟨b,hb,he⟩ := List.infix_iff_getElem?.mp hu
  obtain ⟨a,x,y,r,s,hx,hy,hl,h1,h2,h3⟩ := hsub b (by omega)
  let j := (x.length-b)/R+1
  have hj : x.length < j*R+b := by
    unfold j; rw [Nat.mul_comm]; have := Nat.lt_mul_div_succ (x.length-b) hR; omega
  have hj' : j*R+b ≤ x.length+R := by
    unfold j; rw [Nat.succ_mul]; have := Nat.div_mul_le_self (x.length-b) R; omega
  refine ⟨j,lt_of_mul_lt_mul_right (by omega : j*R < C*R) (Nat.zero_le _),fun t ht => ?_⟩
  have hi : j*R+t < V.length := by omega
  have hi' : j*R+t+k < V.length := by omega
  have hx' := he _ hi
  have hy' := he _ hi'
  rw [hx,List.getElem?_append_right (by omega),List.getElem?_append_left (by omega)] at hx'
  rw [hy,List.getElem?_append_right (by omega),List.getElem?_append_left (by omega),
    show j*R+t+k+b-y.length = j*R+t+b-x.length by omega] at hy'
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi',← hx',← hy']

include d in
theorem gaps [Nat.AtLeastTwo AlphabetSize.card] (w : ℕ → I) : Gaps (F.directive w) := by
  obtain ⟨N,hN⟩ := d.uniform
  obtain ⟨C,hC,hs⟩ := d.scales N
  refine ⟨C,hC,fun R hR => ?_⟩
  obtain ⟨l,hlo,hhi⟩ := hs R hR w
  obtain ⟨p,hp,hw⟩ := hN w l
  apply (d.data.near (F.E w 0 (l+p))).mono
  intro k hk u hu hl
  obtain ⟨a⟩ := d.ok.alphabet
  obtain ⟨m,hm,hm'⟩ := ((d.ok.occurs w 0 hu).and (eventually_ge_atTop (l+p))).exists
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hm'
  have hi := hm a
  rw [block_append,zero_add] at hi
  apply extract hR hi hl
  intro b hb
  obtain ⟨i,x,y,t,s,he,hf,hg,hx,hv⟩ :=
    d.placement w l p hw (u := B F w (l+p) r a) ⟨r,a,List.infix_rfl⟩ hk b (C*R) (hhi p hp) hb
  exact ⟨_,x,y,t,s,he,hf,hg,hx,hv,hlo i⟩

end Frame

open Price

theorem Good.pure [Nat.AtLeastTwo AlphabetSize.card] (h : Good F) (w : ℕ → I) :
    PureSystem (shift (F.directive w) 0) := by
  obtain ⟨d⟩ := h.frame
  let _ := (h.nonempty w 0).to_subtype
  exact (d.gaps w).mean.pure (Price.Directive.shift (F.directive w) 0).continuous (h.minimal w 0)

end Powers
