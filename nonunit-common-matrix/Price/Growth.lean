import Price.Directive

/-! # Primitivity and everywhere growth with no bound on individual rule sizes -/
open Matrix List Filter Finset
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A]
variable {σ : Seq A} {n l : ℕ → ℕ}

theorem PRIC.alphabet (h : PRIC σ n l) : Nonempty A :=
  Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 2) h.letters)

theorem PRIC.row (h : PRIC σ n l) (s m : ℕ) (i : A) :
    ∃ j, 0 < mat σ s m i j := by
  by_contra! hh
  have hz (j : A) := le_antisymm (hh j) (mat_nonneg σ s m i j)
  have he := congrArg (fun M : Matrix A A ℤ => M i i)
    (Matrix.mul_nonsing_inv _ (h.unit_det s m))
  simp [Matrix.mul_apply, hz] at he

theorem PRIC.column (h : PRIC σ n l) (s m : ℕ) (j : A) :
    ∃ i, 0 < mat σ s m i j := by
  by_contra! hh
  have hz (i : A) := le_antisymm (hh i) (mat_nonneg σ s m i j)
  have he := congrArg (fun M : Matrix A A ℤ => M j j)
    (Matrix.nonsing_inv_mul _ (h.unit_det s m))
  simp [Matrix.mul_apply, hz] at he

theorem PRIC.nonempty_block (h : PRIC σ n l) (s m : ℕ) (j : A) :
    0 < (block σ s m j).length := by
  obtain ⟨i, hi⟩ := h.column s m j
  rw [mat_entry] at hi
  by_contra! he
  simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)] at hi

theorem PRIC.positive_after (h : PRIC σ n l) (s : ℕ) :
    ∃ p, ∀ i j, 0 < mat σ s p i j := by
  obtain ⟨b, _, B, hB, hk⟩ := h.positive
  let k := s + b
  have hls : s + b ≤ l k := h.lengths.id_le k
  let p := l k - b - s
  have hp : s + p = l k - b := by unfold p; omega
  refine ⟨p+b, fun i j => ?_⟩
  rw [mat_append, hp, (hk k).2, Matrix.mul_apply]
  obtain ⟨r, hr⟩ := h.row s p i
  exact sum_pos' (fun z _ => mul_nonneg (mat_nonneg _ _ _ _ _) (hB z j).le)
    ⟨r, mem_univ _, mul_pos hr (hB _ _)⟩

theorem PRIC.primitive (h : PRIC σ n l) (s : ℕ) :
    ∀ᶠ p in atTop, ∀ i j, 0 < mat σ s p i j := by
  obtain ⟨p, hp⟩ := h.positive_after s
  refine eventually_atTop.mpr ⟨p, ?_⟩
  intro k hk i j
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [mat_append, Matrix.mul_apply]
  obtain ⟨z, hz⟩ := h.column (s+p) r j
  exact sum_pos' (fun k _ => mul_nonneg (hp i k).le (mat_nonneg _ _ _ _ _))
    ⟨z, mem_univ _, mul_pos (hp i z) hz⟩

theorem PRIC.occurs (h : PRIC σ n l) (s : ℕ) {w : List A} (hw : w ∈ language σ s) :
    ∀ᶠ p in atTop, ∀ j, w <:+: block σ s p j := by
  obtain ⟨m, i, hi⟩ := hw
  obtain ⟨r, hr⟩ := eventually_atTop.mp (h.primitive (s+m))
  refine eventually_atTop.mpr ⟨m+r, fun k hk j => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
  have hpos := hr t (by omega) i j
  rw [mat_entry] at hpos
  have hm : [i] <:+: block σ (s+m) t j :=
    (singleton_infix_iff _ _).2 (count_pos_iff.mp (by exact_mod_cast hpos))
  rw [block_append]
  exact hi.trans (by simpa only [flatMap_singleton] using hm.flatMap (block σ s m))

omit [Fintype A] [DecidableEq A] in
theorem length_lower (φ : Rule A) (u : List A) (D : ℕ)
    (hd : ∀ i, D ≤ (φ i).length) : u.length * D ≤ (u.flatMap φ).length := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [flatMap_cons, length_append, length_cons, Nat.succ_mul]
    have := hd a
    omega

theorem PRIC.growth (h : PRIC σ n l) (s : ℕ) (D : ℕ) :
    ∀ᶠ p in atTop, ∀ j, D ≤ (block σ s p j).length := by
  induction D with
  | zero => exact Eventually.of_forall fun _ _ => Nat.zero_le _
  | succ D ih =>
    by_cases hD : D = 0
    · subst D; exact Eventually.of_forall fun _ _ => h.nonempty_block _ _ _
    obtain ⟨m, hm⟩ := ih.exists
    obtain ⟨r, hr⟩ := eventually_atTop.mp (h.primitive (s+m))
    refine eventually_atTop.mpr ⟨m+r, fun k hk j => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
    have hlen : (Fintype.card A : ℤ) ≤ ((block σ (s+m) t j).length : ℤ) := by
      rw [← sum_counts]
      calc
        _ = ∑ _ : A, (1 : ℤ) := by simp
        _ ≤ _ := sum_le_sum fun i _ => Int.add_one_le_of_lt (hr t (by omega) i j)
    have htwo : 2 ≤ (block σ (s+m) t j).length :=
      h.letters.trans (by exact_mod_cast hlen)
    rw [block_append]
    exact le_trans (by omega : D + 1 ≤ 2 * D)
      ((Nat.mul_le_mul_right D htwo).trans (length_lower _ _ _ hm))

end Price.Directive
