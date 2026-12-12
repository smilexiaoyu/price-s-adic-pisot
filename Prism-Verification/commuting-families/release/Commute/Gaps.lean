import Commute.Placement
import Commute.Language
import Commute.Scale
import Nonunit.Systems

open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open Nonunit (Gaps)
open scoped Topology
noncomputable section
namespace Twin
variable {n : ℕ} [AlphabetSize n] {J : Type*} {F : Bank Letter J}

open Price.Directive
namespace Frame
variable (d : Frame F)

/-- The level l may depend on w, while C does not. -/
theorem scales [Fintype J] (N : ℕ) :
    ∃ C : ℕ, 1 < C ∧ ∀ R : ℕ, 0 < R → ∀ w : F.Path, ∃ l : ℕ,
      (∀ i, 2 * R ≤ (B F w 0 l i).length) ∧
      ∀ p, p ≤ N →
        2 * (F.rate w 0 (l+p) * d.data.L + d.data.L * d.data.D + 2) ≤ ((C*R : ℕ) : ℝ) * d.data.ρ := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ d.data.ℓ univ_nonempty
  let K := 2*d.data.L / d.data.ℓ a
  have hK : 1 ≤ K := (le_div_iff₀ (d.data.pos a)).mpr (by linarith [d.data.upper a,d.data.Lpos])
  obtain ⟨b,hb,hb'⟩ := F.bracket
  let cost := 2 * (K * b ^ (N+1) * d.data.L + d.data.L * d.data.D + 2)
  obtain ⟨c,hc⟩ := exists_nat_gt (cost / d.data.ρ)
  have hc' : cost ≤ ((c+2 : ℕ) : ℝ) * d.data.ρ := by
    push_cast
    linarith [(div_lt_iff₀ d.data.rho_pos).mp hc,d.data.rho_pos]
  refine ⟨c+2,by omega,fun R hR w => ?_⟩
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨l,hl,hu⟩ := hb' w _ (one_le_mul_of_one_le_of_one_le hr hK)
  refine ⟨l,fun i => ?_,fun p hp => ?_⟩
  · have e := d.data.height_le (B F w 0 l i)
    rw [d.size] at e
    have he := mul_le_mul_of_nonneg_left (ha i (mem_univ _)) (F.rate_pos w 0 l).le
    have hm'' := (div_lt_iff₀ (d.data.pos a)).mp (show (R:ℝ)*(2*d.data.L)/d.data.ℓ a < F.rate w 0 l by
      rw [mul_div_assoc]; exact hl)
    have h : 2 * (R:ℝ) ≤ (B F w 0 l i).length :=
      (mul_le_mul_iff_left₀ d.data.Lpos).mp (by linarith)
    exact_mod_cast h
  · have g := mul_le_mul_of_nonneg_right (hu p N hp) d.data.Lpos.le
    have i := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α := ℝ) R)
    unfold cost at i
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
theorem gaps [Fintype J] [Nat.AtLeastTwo AlphabetSize.card] (w : F.Path) : Gaps (F.directive w) := by
  obtain ⟨N,hN⟩ := d.uniform
  obtain ⟨C,hC,hs⟩ := d.scales N
  refine ⟨C,hC,fun R hR => ?_⟩
  obtain ⟨l,hlo,hhi⟩ := hs R hR w
  obtain ⟨p,hp,hw⟩ := hN w l
  apply (d.near w (l+p)).mono
  intro k hk u hu hl
  obtain ⟨a⟩ := (F.ok F.first).alphabet
  obtain ⟨m,hm,hm'⟩ := ((F.occurs w 0 hu).and (eventually_ge_atTop (l+p))).exists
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

theorem Bank.pure (F : Bank Letter J) [Fintype J] [Nat.AtLeastTwo AlphabetSize.card] (w : F.Path) :
    PureSystem (shift (F.directive w) 0) := by
  obtain ⟨d⟩ := F.frame
  let _ := (F.nonempty w 0).to_subtype
  exact (d.gaps w).mean.pure (Price.Directive.shift (F.directive w) 0).continuous (F.minimal w 0)

end Twin
