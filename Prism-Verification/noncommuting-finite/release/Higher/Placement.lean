import Higher.Uniform
import Higher.Returns
open Matrix Filter Finset CommonMatrix
open PaperLib.Pisot.Native hiding block incidence
open Price.Directive
open Nonunit (Hit Meet pop_eq pop_map)
open scoped Topology
noncomputable section
namespace Sadic
variable {d : ℕ} [AlphabetSize d]

theorem cover (τ : Substitution) (u : Word) (n : ℕ) (hu : n < (u.flatMap τ).length) :
    ∃ (x : Word) (i : Letter) (r : Word), u = x ++ i :: r ∧
      (x.flatMap τ).length ≤ n ∧ n < (x.flatMap τ).length + (τ i).length := by
  induction u generalizing n with
  | nil => simp at hu
  | cons i u ih =>
    simp only [List.flatMap_cons,List.length_append] at hu
    by_cases hi : n < (τ i).length
    · exact ⟨[],i,u,rfl,by simp,by simpa⟩
    obtain ⟨x,j,r,hx,ha,hb⟩ := ih (n - (τ i).length) (by omega)
    refine ⟨i::x,j,r,by rw [hx]; rfl,?_⟩
    simp only [List.flatMap_cons,List.length_append]
    omega

theorem pop_B (σ : Sadic.Seq d) (s m : ℕ) (u : Word) :
    population (u.flatMap (B σ s m)) = mat σ s m *ᵥ population u := by
  rw [pop_map]
  change PaperLib.Pisot.Native.incidence _ *ᵥ population u = _
  rw [incB]

theorem length_match (σ : Sadic.Seq d) (l p : ℕ) (v : Population) (k : ℕ)
    (hk : (∑ i, (mat σ 0 (l+p) *ᵥ v) i) = (k : ℤ))
    (x y e f : Word)
    (he : population e = pushPopulation (B σ l p)
      (-v + population y - population x) + population f) :
    ((y.flatMap (B σ l p) ++ f).flatMap (B σ 0 l)).length =
    ((x.flatMap (B σ l p) ++ e).flatMap (B σ 0 l)).length + k := by
  let a := (x.flatMap (B σ l p) ++ e).flatMap (B σ 0 l)
  let b := (y.flatMap (B σ l p) ++ f).flatMap (B σ 0 l)
  have hab : population b = population a + (mat σ 0 (l+p) *ᵥ v) := by
    change population e = PaperLib.Pisot.Native.incidence _ *ᵥ _ + _ at he
    rw [incB] at he
    unfold b a
    rw [pop_B,pop_B,population_append,population_append,pop_B,pop_B,he,
      mat_append σ 0 l p, Nat.zero_add,← mulVec_mulVec,← mulVec_add]
    congr 1
    rw [mulVec_sub,mulVec_add,mulVec_neg]
    abel
  have h := congrArg (fun z : Population => ∑ i, z i) hab
  simp only [Pi.add_apply,sum_add_distrib,hk,pop_eq,sum_counts] at h
  exact_mod_cast h

theorem subword (σ : Sadic.Seq d) (l p : ℕ) (x r : Word) (i : Letter)
    (e : Word) (a : Letter) (t : Word) (he : B σ l p i = e ++ a :: t) :
    (x ++ i :: r).flatMap (B σ 0 (l+p)) =
    (x.flatMap (B σ l p) ++ e).flatMap (B σ 0 l) ++
      (B σ 0 l a ++ (t ++ r.flatMap (B σ l p)).flatMap (B σ 0 l)) := by
  have hc (u : Word) : u.flatMap (B σ 0 (l+p)) =
      (u.flatMap (B σ l p)).flatMap (B σ 0 l) := by
    rw [List.flatMap_assoc]
    apply congrArg (List.flatMap · u)
    funext j
    simp only [B,block_append,zero_add]
  rw [hc]
  simp [he]


variable {σ : Sadic.Seq d} {q : ℝ} {K : ℕ} {f : ℕ → Vec d}

/- Work at the actual integral positions b + W/2 and b + W/2 + k. -/
set_option maxHeartbeats 1600000 in
theorem placement (d : Bounds σ K q) (t : Track σ f) (l p : ℕ) (hw : Wins σ K q l p)
    {u : Word} (hu : u ∈ language σ (l+p))
    {k : ℕ} (hk : Return σ f (l+p) k) (b W : ℕ)
    (hW : ∀ i, 2 * (B σ 0 (l+p) i).length ≤ W)
    (hfit : b + k + W ≤ (u.flatMap (B σ 0 (l+p))).length) :
    ∃ (a : Letter) (x y r s : Word),
      u.flatMap (B σ 0 (l+p)) = x ++ (B σ 0 l a ++ r) ∧
      u.flatMap (B σ 0 (l+p)) = y ++ (B σ 0 l a ++ s) ∧
      y.length = x.length + k ∧ b ≤ x.length ∧
      x.length + (B σ 0 l a).length ≤ b+W := by
  obtain ⟨v,hv,hsmall⟩ := hk
  have hW0 : 0 < W := by
    have h0 : 0 < (B σ 0 (l+p) 0).length := d.pos.nonempty_block _ _ _
    have := hW 0
    omega
  obtain ⟨x,i,r,hx,hi,hi'⟩ := cover (B σ 0 (l+p)) u (b+W/2) (by omega)
  obtain ⟨y,j,u',hy,hj,hj'⟩ := cover (B σ 0 (l+p)) u (b+W/2+k) (by omega)
  let z := -v + population y - population x
  have ho : Cross (mat σ 0 (l+p)) i j z := by
    have hv' : wt (mat σ 0 (l+p)) v = k := hv
    have hwz : wt (mat σ 0 (l+p)) z = -(k : ℤ) + ((y.flatMap (B σ 0 (l+p))).length:ℤ) -
        ((x.flatMap (B σ 0 (l+p))).length:ℤ) := by
      unfold z
      rw [wt_sub,wt_add,wt_neg,wt_word,wt_word,hv']
    rw [Cross,wt_sub,wt_add,hwz,wt_step,wt_step]
    omega
  have hm : ∀ i, |piVec (f (l+p)) (-v) i| ≤ 1 := by
    intro i
    have he : piVec (f (l+p)) (-v) i = -(piVec (f (l+p)) v i) := by
      simp only [piVec, Pi.neg_apply, Int.cast_neg, sum_neg_distrib]; ring
    rw [he,abs_neg]; exact hsmall i
  have hL {x : Word} (hx : x <:+: u) : x ∈ language σ (l+p) := by
    obtain ⟨m,i,h⟩ := hu
    exact show x ∈ language σ (l+p) from ⟨m,i,hx.trans h⟩
  have hz := child d t (hL (x := x) ⟨[],i::r,by simpa using hx.symm⟩)
    (hL (x := y) ⟨[],j::u',by simpa using hy.symm⟩) hm (cross_signs (mat_nonneg σ 0 _) ho)
  obtain ⟨e,f',a,t',g,he,hf,hmatch⟩ := hw i j z hz ho
  let X := (x.flatMap (B σ l p) ++ e).flatMap (B σ 0 l)
  let V := B σ 0 l a
  have heq := (congrArg (List.flatMap (B σ 0 (l+p))) hx).trans
    (subword σ l p x r i e a t' he)
  refine ⟨a,X,_,_,_,heq,(congrArg (List.flatMap (B σ 0 (l+p))) hy).trans
    (subword σ l p y u' j f' a g hf),length_match σ l p v k hv x y e f' hmatch,?_⟩
  have comp (v : Word) : v.flatMap (B σ 0 (l+p)) = (v.flatMap (B σ l p)).flatMap (B σ 0 l) := by
    rw [List.flatMap_assoc]
    apply congrArg (List.flatMap · v)
    funext j
    simp only [B,block_append,zero_add]
  have img : B σ 0 (l+p) i = (B σ l p i).flatMap (B σ 0 l) := by
    simp only [B,block_append,zero_add]
  have hwi := hW i
  rw [comp] at hi
  rw [comp,img,he] at hi'
  rw [img,he] at hwi
  change b ≤ X.length ∧ X.length + V.length ≤ b+W
  unfold X V
  simp only [List.flatMap_append,List.flatMap_cons,List.length_append] at hi' hwi ⊢
  omega

end Sadic

