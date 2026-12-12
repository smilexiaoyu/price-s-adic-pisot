import Powers.Uniform
import Nonunit.Gaps
open Nonunit (Hit pop_map pop_eq)
open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open scoped Topology
noncomputable section
namespace Powers

variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Bank Letter I}

open Price.Directive
namespace Frame
variable (d : Frame F)

theorem cover (u : Word) (t : ℝ) (ht : 0 ≤ t) (hu : t < d.data.H (population u)) :
    ∃ (p : Word) (i : Letter) (r : Word), u = p ++ i :: r ∧
      d.data.H (population p) ≤ t ∧ t < d.data.H (population p) + d.data.ℓ i := by
  induction u generalizing t with
  | nil => simp [population_nil] at hu; linarith
  | cons i u ih =>
    rw [population_cons,map_add,show d.data.H (step i) = _ from physicalHeight_step d.data.ℓ i] at hu
    by_cases hi : t < d.data.ℓ i
    · exact ⟨[],i,u,rfl,by simpa [population_nil],by simpa [population_nil]⟩
    obtain ⟨p,j,r,hp,ha,hb⟩ := ih (t - d.data.ℓ i) (by linarith) (by linarith)
    refine ⟨i::p,j,r,by rw [hp]; rfl,?_⟩
    rw [population_cons,map_add,show d.data.H (step i) = _ from physicalHeight_step d.data.ℓ i]
    constructor <;> linarith

theorem height_map (w : ℕ → I) (s m : ℕ) (u : Word) :
    d.data.H (population (u.flatMap (B F w s m))) = d.data.β ^ F.E w s m * d.data.H (population u) := by
  rw [pop_map]; exact physicalHeight_pushPopulation _ _ _ (d.lens w s m) _

theorem pop_B (F : Bank Letter I) (w : ℕ → I) (s m : ℕ) (u : Word) :
    population (u.flatMap (B F w s m)) = F.matrix ^ F.E w s m *ᵥ population u := by
  rw [pop_map]
  change incidence _ *ᵥ population u = _
  rw [incB]

theorem length_match (w : ℕ → I) (l p : ℕ) (v : Population) (k : ℕ)
    (hk : (∑ i, (F.matrix ^ F.E w 0 (l+p) *ᵥ v) i) = (k : ℤ))
    (x y e f : Word)
    (he : population e = pushPopulation (B F w l p)
      (-v + population y - population x) + population f) :
    ((y.flatMap (B F w l p) ++ f).flatMap (B F w 0 l)).length =
    ((x.flatMap (B F w l p) ++ e).flatMap (B F w 0 l)).length + k := by
  let a := (x.flatMap (B F w l p) ++ e).flatMap (B F w 0 l)
  let b := (y.flatMap (B F w l p) ++ f).flatMap (B F w 0 l)
  have hab : population b = population a + (F.matrix ^ F.E w 0 (l+p) *ᵥ v) := by
    change population e = incidence _ *ᵥ _ + _ at he
    rw [incB] at he
    unfold b a
    rw [pop_B,pop_B,population_append,population_append,pop_B,pop_B,he,
      F.add w 0 l p, Nat.zero_add, pow_add,← mulVec_mulVec,← mulVec_add]
    congr 1
    rw [mulVec_sub,mulVec_add,mulVec_neg]
    abel
  have h := congrArg (fun z : Population => ∑ i, z i) hab
  simp only [Pi.add_apply,sum_add_distrib,hk,pop_eq,sum_counts] at h
  exact_mod_cast h

theorem subword (w : ℕ → I) (l p : ℕ) (x r : Word) (i : Letter)
    (e : Word) (a : Letter) (t : Word) (he : B F w l p i = e ++ a :: t) :
    (x ++ i :: r).flatMap (B F w 0 (l+p)) =
    (x.flatMap (B F w l p) ++ e).flatMap (B F w 0 l) ++
      (B F w 0 l a ++ (t ++ r.flatMap (B F w l p)).flatMap (B F w 0 l)) := by
  have hc (u : Word) : u.flatMap (B F w 0 (l+p)) =
      (u.flatMap (B F w l p)).flatMap (B F w 0 l) := by
    rw [List.flatMap_assoc]
    apply congrArg (List.flatMap · u)
    funext j
    simp only [B,block_append,zero_add]
  rw [hc]
  simp [he]

theorem push_cut (w : ℕ → I) (l p : ℕ) (x : Word) (i : Letter)
    (e : Word) (a : Letter) (t : Word) (he : B F w l p i = e ++ a :: t) :
    let u := (x.flatMap (B F w l p) ++ e).flatMap (B F w 0 l)
    d.data.β ^ F.E w 0 (l+p) * d.data.H (population x) ≤ d.data.H (population u) ∧
    d.data.H (population (u ++ B F w 0 l a)) ≤ d.data.β ^ F.E w 0 (l+p) * (d.data.H (population x) + d.data.ℓ i) := by
  dsimp only
  rw [population_append,map_add,d.height_map,population_append,map_add,d.height_map,d.size,F.add w 0 l p, Nat.zero_add, pow_add]
  have hp := pow_pos d.data.bpos (F.E w 0 l)
  have h := d.data.height_cut _ (d.lens w l p) he
  constructor
  · linarith [mul_nonneg hp.le (d.data.nonneg e)]
  · linarith [mul_le_mul_of_nonneg_left h hp.le]

def Wins (w : ℕ → I) (l p : ℕ) := ∀ i j, ∀ z ∈ d.data.Pool,
    PositiveParentOverlap d.data.ℓ i j z → Hit (B F w l p) i j z

set_option maxHeartbeats 1600000 in
theorem placement (w : ℕ → I) (l p : ℕ) (hw : d.Wins w l p)
    {u : Word} (hu : u ∈ language (F.directive w) (l+p))
    {k : ℕ} (hk : d.data.Return (F.E w 0 (l+p)) k) (b W : ℕ)
    (hW : 2 * (d.data.β ^ F.E w 0 (l+p) * d.data.L + d.data.L * d.data.D + 2) ≤ W * d.data.ρ)
    (hfit : b + k + W ≤ (u.flatMap (B F w 0 (l+p))).length) :
    ∃ (a : Letter) (x y r s : Word),
      u.flatMap (B F w 0 (l+p)) = x ++ (B F w 0 l a ++ r) ∧
      u.flatMap (B F w 0 (l+p)) = y ++ (B F w 0 l a ++ s) ∧
      y.length = x.length + k ∧ b ≤ x.length ∧
      x.length + (B F w 0 l a).length ≤ b+W := by
  obtain ⟨v,hv,hsmall,hd⟩ := hk
  rw [d.data.scale] at hd
  let c := d.data.β ^ F.E w 0 (l+p)
  let T := (b : ℝ) * d.data.ρ + c * d.data.L + d.data.L * d.data.D + 2
  have hc : 0 < c := pow_pos d.data.bpos _
  have hr := d.data.rho_pos
  have hk0 := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hr.le
  have h0 : 1 < T := by
    unfold T
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hr.le,
      mul_nonneg hc.le d.data.Lpos.le,mul_nonneg d.data.Lpos.le d.data.hd]
  have hu' : u.flatMap (B F w 0 (l+p)) ∈ language (F.directive w) 0 :=
    inflate_mem (s := 0) (n := l+p) (by simpa)
  have hh := (abs_le.mp (d.error hu')).1
  rw [d.height_map] at hh
  have hl : ((b : ℝ) + k + W)*d.data.ρ ≤ (u.flatMap (B F w 0 (l+p))).length * d.data.ρ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hfit) hr.le
  have ht : T + k*d.data.ρ + 1 < c*d.data.H (population u) := by
    unfold T c
    linarith [mul_nonneg (pow_pos d.data.bpos (F.E w 0 (l+p))).le d.data.Lpos.le]
  have hd' : |c * d.data.H v - (k : ℝ)*d.data.ρ| ≤ 1 := hd
  obtain ⟨x,i,r,hx,hi,hi'⟩ := d.cover u (T/c) (div_nonneg (by linarith) hc.le)
    ((div_lt_iff₀ hc).mpr (by linarith))
  have hY : 0 ≤ T/c + d.data.H v := by
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [mul_zero,mul_add, mul_div_cancel₀ _ hc.ne']
    linarith [(abs_le.mp hd').1]
  have hY' : T/c + d.data.H v < d.data.H (population u) := by
    apply (mul_lt_mul_iff_right₀ hc).mp
    rw [mul_add, mul_div_cancel₀ _ hc.ne']
    linarith [(abs_le.mp hd').2]
  obtain ⟨y,j,q,hy,hj,hj'⟩ := d.cover u _ hY hY'
  let z := -v + population y - population x
  have ho : PositiveParentOverlap d.data.ℓ i j z := by
    have he : physicalHeight d.data.ℓ z = -d.data.H v + d.data.H (population y) - d.data.H (population x) := by
      simp only [z,Nonunit.Model.H,map_sub,map_add,map_neg]
    refine ⟨T/c - d.data.H (population x), min (d.data.ℓ i) (physicalHeight d.data.ℓ z + d.data.ℓ j),
      lt_min (by linarith) (by rw [he]; linarith),by linarith,min_le_left ..,?_,min_le_right ..⟩
    rw [he]; linarith
  have hm : ∀ i, |piVec d.data.f (-v) i| ≤ 1 := by
    intro i
    have he : piVec d.data.f (-v) i = -(piVec d.data.f v i) := by
      simp only [piVec, Pi.neg_apply, Int.cast_neg, sum_neg_distrib]; ring
    rw [he,abs_neg]; exact hsmall i
  have hL {x : Word} (hx : x <:+: u) : x ∈ language (F.directive w) (l+p) := by
    obtain ⟨m,i,hi⟩ := hu
    exact show x ∈ language (F.directive w) (l+p) from ⟨m,i,hx.trans hi⟩
  have hz := d.pool_child (hL (x := x) ⟨[],i::r,by simpa using hx.symm⟩)
    (hL (x := y) ⟨[],j::q,by simpa using hy.symm⟩) hm ho
  obtain ⟨e,f,a,t,g,he,hf,hmatch⟩ := hw i j z hz ho
  let X := (x.flatMap (B F w l p) ++ e).flatMap (B F w 0 l)
  let V := B F w 0 l a
  have heq := (congrArg (List.flatMap (B F w 0 (l+p))) hx).trans
    (subword w l p x r i e a t he)
  refine ⟨a,X,_,_,_,heq,(congrArg (List.flatMap (B F w 0 (l+p))) hy).trans
    (subword w l p y q j f a g hf),length_match w l p v k hv x y e f hmatch,?_⟩
  have hup {P : Word} (hP : P <:+: u.flatMap (B F w 0 (l+p))) :
      |d.data.H (population P) - P.length * d.data.ρ| ≤ d.data.L*d.data.D := by
    obtain ⟨m,i,h⟩ := hu'
    exact d.error (w := w) (s := 0) ⟨m,i,hP.trans h⟩
  have ha := (hup (P := X) ⟨[],V ++ (t ++ r.flatMap (B F w l p)).flatMap (B F w 0 l),heq.symm⟩)
  have hb := (hup (P := X ++ V) ⟨[],(t ++ r.flatMap (B F w l p)).flatMap (B F w 0 l),by rw [List.nil_append,List.append_assoc]; exact heq.symm⟩)
  rw [List.length_append,Nat.cast_add] at hb
  have hcut : c * d.data.H (population x) ≤ d.data.H (population X) ∧
      d.data.H (population (X ++ V)) ≤ c * (d.data.H (population x) + d.data.ℓ i) :=
    d.push_cut w l p x i e a t he
  have hA := (le_div_iff₀ hc).mp hi
  have hB := (div_lt_iff₀ hc).mp hi'
  have hC := mul_le_mul_of_nonneg_left (d.data.upper i) hc.le
  change 2 * (c * d.data.L + d.data.L * d.data.D + 2) ≤ W * d.data.ρ at hW
  unfold T at hA hB
  constructor
  · have ha' : (b : ℝ) ≤ X.length :=
      (mul_le_mul_iff_left₀ hr).mp (by linarith [(abs_le.mp ha).2])
    exact_mod_cast ha'
  · have hb' : (X.length : ℝ) + V.length ≤ (b : ℝ) + W :=
      (mul_le_mul_iff_left₀ hr).mp (by linarith [(abs_le.mp hb).1])
    exact_mod_cast hb'
end Frame
end Powers
