import Price.Growth

/-! # Cutting level words at the two ends of an arbitrary factor -/
open List Finset Filter

namespace Price.Directive
variable {A : Type*} {σ : Seq A} {n l : ℕ → ℕ}

theorem cut_left (φ : Rule A) {K : ℕ} (hK : ∀ a, (φ a).length ≤ K) (w : List A) (m : ℕ) :
    ∃ p u : List A, u <:+ w ∧ p.length ≤ K ∧
      (w.flatMap φ).drop m = p ++ u.flatMap φ := by
  induction w generalizing m with
  | nil => exact ⟨[], [], nil_suffix, Nat.zero_le _, by simp⟩
  | cons a w ih =>
    rw [List.flatMap_cons]
    by_cases h : m ≤ (φ a).length
    · exact ⟨(φ a).drop m, w, suffix_cons _ _, by simp; have := hK a; omega,
        drop_append_of_le_length h⟩
    obtain ⟨p, u, hu, hp, he⟩ := ih (m - (φ a).length)
    rw [drop_append, drop_eq_nil_of_le (by omega : (φ a).length ≤ m), nil_append]
    exact ⟨p, u, hu.trans (suffix_cons _ _), hp, he⟩

theorem cut_right (φ : Rule A) {K : ℕ} (hK : ∀ a, (φ a).length ≤ K) (w : List A) (m : ℕ) :
    ∃ u p : List A, u <+: w ∧ p.length ≤ K ∧
      (w.flatMap φ).take m = u.flatMap φ ++ p := by
  induction w generalizing m with
  | nil => exact ⟨[], [], nil_prefix, Nat.zero_le _, by simp⟩
  | cons a w ih =>
    rw [List.flatMap_cons]
    by_cases h : m ≤ (φ a).length
    · refine ⟨[], (φ a).take m, nil_prefix, ?_, ?_⟩
      · rw [length_take]; exact (min_le_right _ _).trans (hK a)
      · rw [take_append_of_le_length h]; rfl
    obtain ⟨u, p, ⟨v, hv⟩, hp, he⟩ := ih (m - (φ a).length)
    refine ⟨a :: u, p, ⟨v, by simp [hv]⟩, hp, ?_⟩
    rw [take_append, take_of_length_le (by omega : (φ a).length ≤ m), he,
      List.flatMap_cons, List.append_assoc]

theorem split_factor (φ : Rule A) {K : ℕ} (hK : ∀ a, (φ a).length ≤ K)
    {w t : List A} (ht : t <:+: w.flatMap φ) :
    ∃ p u q : List A, u <:+: w ∧ p.length ≤ K ∧ q.length ≤ K ∧ t = p ++ u.flatMap φ ++ q := by
  obtain ⟨a, b, hab⟩ := ht
  obtain ⟨p, v, hv, hp, he⟩ := cut_left φ hK w a.length
  rw [← hab, List.append_assoc, drop_left] at he
  obtain ⟨u, q, hu, hq, huq⟩ := cut_right φ hK v (t.length - p.length)
  refine ⟨p.take t.length, u, q, hu.isInfix.trans hv.isInfix,
    by rw [length_take]; exact (min_le_right _ _).trans hp, hq, ?_⟩
  have he' := congrArg (List.take t.length) he
  rwa [take_left, take_append, huq, ← append_assoc] at he'

variable [Fintype A] [DecidableEq A]

theorem PRIC.decompose (h : PRIC σ n l) (s m : ℕ) :
    ∃ K : ℕ, ∀ t ∈ language σ s, ∃ p u q : List A, u ∈ language σ (s+m) ∧
      p.length ≤ K ∧ q.length ≤ K ∧ t = p ++ u.flatMap (block σ s m) ++ q := by
  let _ : Nonempty A := h.alphabet
  obtain ⟨K, hK⟩ := Finite.exists_le fun a => (block σ s m a).length
  refine ⟨K, fun t ht => ?_⟩
  obtain ⟨k, hk, hkm⟩ := ((h.occurs s ht).and (eventually_ge_atTop m)).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  obtain ⟨a⟩ := h.alphabet
  have hi := hk a
  rw [block_append] at hi
  obtain ⟨p, u, q, hu, hp, hq, he⟩ := split_factor _ hK hi
  exact ⟨p, u, q, ⟨j, a, hu⟩, hp, hq, he⟩

theorem PRIC.uniform_recurrence (h : PRIC σ n l) (s : ℕ)
    {w : List A} (hw : w ∈ language σ s) :
    ∃ K, ∀ v ∈ language σ s, K ≤ v.length → w <:+: v := by
  obtain ⟨m, hm⟩ := (h.occurs s hw).exists
  obtain ⟨K, hK⟩ := h.decompose s m
  refine ⟨2*K+1, fun v hv hlen => ?_⟩
  obtain ⟨p, u, q, _, hp, hq, rfl⟩ := hK v hv
  cases u with
  | nil => simp at hlen; omega
  | cons a u =>
    rw [flatMap_cons]
    exact (hm a).trans (by rw [← append_assoc, append_assoc (p ++ _)]; exact infix_append _ _ _)

end Price.Directive
