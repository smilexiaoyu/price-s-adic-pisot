import Price.Ends
import Price.Edges

/-! # A missing overlap forces a macroscopic edge loss between two permutations -/
open Matrix Filter Topology List Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A}

def levelOf (e : (A → ℤ) × A) : ℕ := (∑ i, e.1 i).toNat

theorem levelOf_edge (p : List A) (a : A) : levelOf (counts p,a) = p.length := by
  simp [levelOf,sum_counts]

theorem inside_edge (a v b : List A) {z : A → ℤ} {i : A}
    (hh : (z,i) ∈ edges (a ++ v ++ b))
    (hl : a.length ≤ levelOf (z,i)) (hr : levelOf (z,i) < a.length + v.length) :
    ∃ p t, v = p ++ i :: t ∧ counts a + counts p = z := by
  obtain ⟨w,t,hw,rfl⟩ := (mem_edges ..).mp hh
  rw [levelOf_edge] at hl hr
  obtain ⟨p,j,u,hv,hp⟩ := edge_at v (w.length - a.length) (by omega)
  rw [hv,← List.append_assoc,List.append_assoc (a ++ p),cons_append] at hw
  obtain ⟨he,ht⟩ := List.append_inj hw (by rw [List.length_append]; omega)
  have hji : j = i := (List.cons.inj ht).1
  subst j
  exact ⟨p,u,hv,by rw [← counts_append, he]⟩

theorem missing_length (a b v w : List A)
    (hm : ∀ (i : A) (p q t u : List A), v = p ++ i :: t → w = q ++ i :: u →
      counts a + counts p ≠ counts b + counts q) :
    min (a ++ v).length (b ++ w).length ≤ max a.length b.length +
      loss ((a ++ v) ++ (b ++ w)) ((b ++ w) ++ (a ++ v)) := by
  let X := (a ++ v) ++ (b ++ w)
  let Y := (b ++ w) ++ (a ++ v)
  let I := Ico (max a.length b.length) (min (a ++ v).length (b ++ w).length)
  have hi : I ⊆ (edges X \ edges Y).image levelOf := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hd
    rw [max_le_iff] at h₁
    rw [lt_min_iff,length_append,length_append] at h₂
    obtain ⟨p,i,t,hv,hp⟩ := edge_at v (d - a.length) (by omega)
    have hl : levelOf (counts (a ++ p),i) = d := by rw [levelOf_edge,length_append]; omega
    refine Finset.mem_image.mpr ⟨(counts (a ++ p),i),Finset.mem_sdiff.mpr ⟨?_,?_⟩,hl⟩
    · apply (mem_edges ..).mpr
      exact ⟨a ++ p, t ++ (b ++ w), by simp [X,hv], rfl⟩
    · intro hh
      obtain ⟨q,u,hw,he⟩ := inside_edge b w (a ++ v) hh
        (by rw [hl]; exact h₁.2) (by rw [hl]; exact h₂.2)
      exact hm i p q t u hv hw ((counts_append a p).symm.trans he.symm)
  have hk := (card_le_card hi).trans Finset.card_image_le
  unfold I at hk
  rw [Nat.card_Ico] at hk
  change _ ≤ _ + (edges X \ edges Y).card
  omega

theorem NoEdge.lower {s : ℕ} {j k : A} {z : A → ℤ} (hn : NoEdge σ s j k z)
    (a b : List A) (he : counts b = counts a + z) :
    let φ := block σ 0 s
    let U := a ++ [j]
    let V := b ++ [k]
    min (U.flatMap φ).length (V.flatMap φ).length ≤
      max (a.flatMap φ).length (b.flatMap φ).length +
      loss ((U ++ V).flatMap φ) ((V ++ U).flatMap φ) := by
  dsimp only
  simp only [flatMap_append,flatMap_singleton]
  apply missing_length
  intro i p q t u hj hk hh
  rw [counts_flatMap, counts_flatMap, he, mulVec_add, add_assoc] at hh
  exact hn i p q t u hj hk (add_left_cancel hh)

end Price.Directive
