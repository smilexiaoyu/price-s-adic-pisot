import Nonunit.Perron
open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open scoped Topology
noncomputable section
namespace Nonunit

variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

def Meet (u v : Word) (z : Population) : Prop :=
  ∃ (x y : Word) (a : Letter) (s t : Word), u = x ++ a :: s ∧ v = y ++ a :: t ∧
    population x = z + population y

def Hit (σ : Substitution) (i j : Letter) (z : Population) : Prop :=
  Meet (σ i) (σ j) (pushPopulation σ z)

theorem pop_map (σ : Substitution) (w : Word) :
    population (w.flatMap σ) = pushPopulation σ (population w) := by
  rw [← substitute_def, population_substitute]

theorem cut_map (σ : Substitution) (w p t : Word) (i : Letter)
    (h : w.flatMap σ = p ++ i :: t) :
    ∃ x a r q u, w = x ++ a :: r ∧ σ a = q ++ i :: u ∧ p = x.flatMap σ ++ q := by
  induction w generalizing p with
  | nil => simp at h
  | cons a w ih =>
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨q,hq,ht⟩|⟨q,hq,ht⟩
    · obtain ⟨x,b,r,s,u,hx,hb,he⟩ := ih q ht
      exact ⟨a :: x,b,r,s,u,by rw [hx]; rfl,hb,by simp [hq,he]⟩
    · cases q with
      | nil =>
        obtain ⟨x,b,r,s,u,hx,hb,he⟩ := ih [] (by simpa using ht.symm)
        exact ⟨a :: x,b,r,s,u,by rw [hx]; rfl,hb,by simp only [List.flatMap_cons, List.append_assoc, ← he]; simp [hq]⟩
      | cons b q =>
        simp only [List.cons_append,List.cons.injEq] at ht
        exact ⟨[],a,w,p,q,rfl,by rw [hq,ht.1],by simp⟩

theorem meet_map (σ : Substitution) (u v : Word) (z : Population) :
    Meet (u.flatMap σ) (v.flatMap σ) (pushPopulation σ z) ↔
      ∃ (x y : Word) (a b : Letter) (r s : Word), u = x ++ a :: r ∧ v = y ++ b :: s ∧
        Hit σ a b (z + population y - population x) := by
  constructor
  · rintro ⟨p,q,i,t,l,hp,hq,h⟩
    obtain ⟨x,a,r,e,g,hx,ha,rfl⟩ := cut_map σ u p t i hp
    obtain ⟨y,b,s,f,k,hy,hb,rfl⟩ := cut_map σ v q l i hq
    refine ⟨x,y,a,b,r,s,hx,hy,e,f,i,g,k,ha,hb,?_⟩
    rw [population_append,pop_map,population_append,pop_map] at h
    rw [map_sub,map_add]
    apply add_left_cancel (a := pushPopulation σ (population x))
    rw [h]; abel
  · rintro ⟨x,y,a,b,r,s,rfl,rfl,e,f,i,g,k,ha,hb,h⟩
    refine ⟨x.flatMap σ ++ e,y.flatMap σ ++ f,i,g ++ r.flatMap σ,k ++ s.flatMap σ,
      by simp [ha],by simp [hb],?_⟩
    rw [population_append,pop_map,population_append,pop_map,h,map_sub,map_add]
    abel

theorem hit_self (σ : Substitution) (i : Letter) (hi : σ i ≠ []) : Hit σ i i 0 := by
  obtain ⟨a,r,he⟩ := List.exists_cons_of_ne_nil hi
  exact ⟨[],[],a,r,r,he,he,by simp⟩

theorem hit_block (F : Family Letter I) (w : ℕ → I) (s m k : ℕ)
    (i j : Letter) (z : Population) :
    Hit (B F w s (m+k)) i j z ↔
    Meet ((B F w (s+m) k i).flatMap (B F w s m))
      ((B F w (s+m) k j).flatMap (B F w s m))
      (pushPopulation (B F w s m) (pushPopulation (B F w (s+m) k) z)) := by
  have he : pushPopulation (B F w s (m+k)) z =
      pushPopulation (B F w s m) (pushPopulation (B F w (s+m) k) z) := by
    change incidence _ *ᵥ z = incidence _ *ᵥ (incidence _ *ᵥ z)
    rw [incB,incB,incB,pow_add,mulVec_mulVec]
  unfold Hit
  rw [he]
  simp only [B, Price.Directive.block_append]

namespace Model
variable (d : Model F)

theorem nonneg (w : Word) : 0 ≤ d.H (population w) := by
  induction w with
  | nil => simp [population_nil]
  | cons i w ih =>
    rw [population_cons,map_add,H,physicalHeight_step]
    exact add_nonneg (d.pos i).le ih

theorem height_cut (τ : Substitution) {c : ℝ} (hl : IsPerronLength τ c d.ℓ)
    {i a : Letter} {x r : Word} (hx : τ i = x ++ a :: r) :
    d.H (population x) + d.ℓ a ≤ c * d.ℓ i := by
  have he : d.H (population (τ i)) = c * d.ℓ i := by
    rw [H,physicalHeight_eq_int_dot]
    exact hl.2 i
  rw [← he,hx,population_append,population_cons,map_add,map_add,
    show d.H (step a) = _ from physicalHeight_step d.ℓ a]
  linarith [d.nonneg r]

theorem parent (τ : Substitution) {c : ℝ} (hc : 0 < c)
    (hl : IsPerronLength τ c d.ℓ)
    {i j a b : Letter} {x y r s : Word} {z : Population}
    (hx : τ i = x ++ a :: r) (hy : τ j = y ++ b :: s)
    (ho : PositiveParentOverlap d.ℓ a b (pushPopulation τ z + population y - population x)) :
    PositiveParentOverlap d.ℓ i j z := by
  obtain ⟨t,u,ht,ht0,hu,ht',hu'⟩ := ho
  rw [map_sub,map_add,physicalHeight_pushPopulation τ c d.ℓ hl] at ht' hu'
  refine ⟨(d.H (population x) + t) / c,(d.H (population x) + u) / c,
    (div_lt_div_iff_of_pos_right hc).mpr (by linarith),
    div_nonneg (add_nonneg (d.nonneg x) ht0) hc.le,
    (div_le_iff₀ hc).mpr ?_,(le_div_iff₀ hc).mpr ?_,(div_le_iff₀ hc).mpr ?_⟩
  · linarith [d.height_cut τ hl hx]
  · unfold H; linarith [show 0 ≤ physicalHeight d.ℓ (population y) from d.nonneg y]
  · have hh := d.height_cut τ hl hy
    unfold H at *
    linarith

theorem hit_positive (w : ℕ → I) (s m : ℕ) {i j : Letter} {z : Population}
    (h : Hit (B F w s m) i j z) : PositiveParentOverlap d.ℓ i j z := by
  obtain ⟨x,y,a,r,t,hx,hy,he⟩ := h
  apply d.parent _ (pow_pos d.bpos m) (d.lens w s m) hx hy
  rw [← he,sub_self]
  exact ⟨0,d.ℓ a,d.pos a,le_rfl,le_rfl,by simp,by simp⟩
end Model
end Nonunit
