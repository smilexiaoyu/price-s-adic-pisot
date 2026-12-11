import Nonunit.Placement
open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open scoped Topology
noncomputable section
namespace Nonunit

variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

open Price.Directive

def Gaps (σ : Price.Directive.Seq Letter) : Prop :=
  ∃ C : ℕ, 1 < C ∧ ∀ R : ℕ, 0 < R → Near fun k =>
    ∀ u ∈ language σ 0, k + C * R ≤ u.length →
      ∃ j < C, ∀ t < R, u[j*R+t]? = u[j*R+t+k]?

namespace Model
variable (d : Model F) [Nonempty I]

omit [Nonempty I] in
theorem height_le (u : Word) : d.H (population u) ≤ u.length * d.L := by
  induction u with
  | nil => simp [population_nil]
  | cons i u ih =>
    rw [population_cons,map_add,show d.H (step i) = _ from physicalHeight_step d.ℓ i,
      List.length_cons,Nat.cast_add,Nat.cast_one,add_mul]
    linarith [d.upper i]

theorem scales (N : ℕ) :
    ∃ C : ℕ, 1 < C ∧ ∀ R : ℕ, 0 < R → ∃ l : ℕ,
      (∀ w : ℕ → I, ∀ i, 2 * R ≤ (B F w 0 l i).length) ∧
      ∀ p ≤ N, 2 * (d.β ^ (l+p) * d.L + d.L * d.D + 2) ≤ ((C*R : ℕ) : ℝ) * d.ρ := by
  obtain ⟨a,_,ha⟩ := exists_min_image univ d.ℓ univ_nonempty
  let K := 2*d.L / d.ℓ a
  have hK : 1 ≤ K := (le_div_iff₀ (d.pos a)).mpr (by linarith [d.upper a,d.Lpos])
  let Q := 2 * (K * d.β * d.β ^ N * d.L + d.L * d.D + 2)
  obtain ⟨c,hc⟩ := exists_nat_gt (Q / d.ρ)
  have hc' : Q ≤ ((c+2 : ℕ) : ℝ) * d.ρ := by
    push_cast
    linarith [(div_lt_iff₀ d.rho_pos).mp hc,d.rho_pos]
  refine ⟨c+2,by omega,fun R hR => ?_⟩
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨m,hm,hm'⟩ := exists_nat_pow_near (one_le_mul_of_one_le_of_one_le hr hK) d.hb
  refine ⟨m+1,fun w i => ?_,fun p hp => ?_⟩
  · have e := d.height_le (B F w 0 (m+1) i)
    rw [d.size] at e
    have he := mul_le_mul_of_nonneg_left (ha i (mem_univ _)) (pow_pos d.bpos (m+1)).le
    have hm'' := (div_lt_iff₀ (d.pos a)).mp (show (R:ℝ)*(2*d.L)/d.ℓ a < d.β ^ (m+1) by
      rw [mul_div_assoc]; exact hm')
    have h : 2 * (R:ℝ) ≤ (B F w 0 (m+1) i).length :=
      (mul_le_mul_iff_left₀ d.Lpos).mp (by linarith)
    exact_mod_cast h
  · have e := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm d.bpos.le) (pow_pos d.bpos N).le
    have f := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ d.hb.le hp)
      (pow_pos d.bpos (m+1)).le
    rw [pow_succ] at f
    have g := mul_le_mul_of_nonneg_right (f.trans e) d.Lpos.le
    have i := mul_le_mul_of_nonneg_left hc' (Nat.cast_nonneg (α := ℝ) R)
    unfold Q at i
    rw [pow_add,pow_succ,Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_right hr (mul_nonneg d.Lpos.le d.hd)]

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
  obtain ⟨l,hlo,hhi⟩ := hs R hR
  obtain ⟨p,hp,hw⟩ := hN w l
  apply (d.near (l+p)).mono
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
  exact ⟨_,x,y,t,s,he,hf,hg,hx,hv,hlo w i⟩

end Model
end Nonunit
