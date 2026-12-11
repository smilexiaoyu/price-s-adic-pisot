import Price.Factors

/-! # Frequencies and the original discrepancy constant at balanced cuts

The proof compares words through a common multiple of their lengths.
-/
open Filter Finset List Set

namespace Price.Directive

variable {A : Type*} {σ : Seq A} {s C : ℕ} {n l : ℕ → ℕ}

theorem factor_mem {u w : List A} (hw : w ∈ language σ s) (hu : u <:+: w) :
    u ∈ language σ s := by
  obtain ⟨r, j, h⟩ := hw
  exact ⟨r, j, hu.trans h⟩

variable [DecidableEq A]

theorem Balanced.multiple (h : Balanced (language σ s) C) {w : List A}
    (hw : w ∈ language σ s) (i : A) (q : ℕ) {t : List A}
    (ht : t ∈ language σ s) (hl : t.length = q * w.length) :
    |counts t i - q * counts w i| ≤ (q : ℤ) * C := by
  induction q generalizing t with
  | zero =>
    simp only [zero_mul, length_eq_zero_iff] at hl
    subst t
    simp [counts]
  | succ q ih =>
    rw [Nat.succ_mul] at hl
    have hx := h _ (factor_mem ht (take_prefix w.length t).isInfix) w hw
      (by simp [hl]) i
    have hy := ih (factor_mem ht (drop_suffix w.length t).isInfix)
      (by simp [hl])
    have he : counts t i = counts (t.take w.length) i + counts (t.drop w.length) i := by
      conv => lhs; rw [← take_append_drop w.length t]
      rw [counts_append]; rfl
    rw [he, Nat.cast_succ]
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith

noncomputable def num (i : A) (w : List A) : ℝ := counts w i

theorem num_nonneg (i : A) (w : List A) : 0 ≤ num i w := by
  unfold num counts
  positivity

theorem num_le (i : A) (w : List A) : num i w ≤ w.length := by
  unfold num counts
  exact_mod_cast (List.count_le_length (a := i) (l := w))

theorem num_append (i : A) (u v : List A) : num i (u ++ v) = num i u + num i v := by
  simp [num, counts_append]

def Discrepancy (σ : Seq A) (s : ℕ) (f : A → ℝ) (D : ℝ) : Prop :=
  ∀ w ∈ language σ s, ∀ i, |num i w - (w.length : ℝ) * f i| ≤ D

def Frequencies (σ : Seq A) (s : ℕ) (f : A → ℝ) : Prop :=
  ∃ D : ℝ, Discrepancy σ s f D

variable [Fintype A]

theorem PRIC.exact_length (h : PRIC σ n l) (s m : ℕ) :
    ∃ w ∈ language σ s, w.length = m := by
  obtain ⟨j⟩ := h.alphabet
  obtain ⟨r, hr⟩ := (h.growth s m).exists
  exact ⟨_, ⟨r, j, (take_prefix m _).isInfix⟩, by simp [hr j]⟩

theorem PRIC.cross (h : PRIC σ n l) (hb : Balanced (language σ s) C)
    {w v : List A} (hw : w ∈ language σ s) (hv : v ∈ language σ s) (i : A) :
    (num i w - C) * v.length ≤ (num i v + C) * w.length := by
  obtain ⟨t, ht, hl⟩ := h.exact_length s (v.length * w.length)
  have hw' := (abs_le.mp (hb.multiple hw i v.length ht hl)).1
  have hv' := (abs_le.mp (hb.multiple hv i w.length ht (hl.trans (Nat.mul_comm _ _)))).2
  have he : (counts w i - C) * v.length ≤ (counts v i + C) * w.length := by linarith
  unfold num
  exact_mod_cast he

theorem PRIC.discrepancy_balanced (h : PRIC σ n l)
    (hb : Balanced (language σ s) C) :
    ∃ f, Discrepancy σ s f C := by
  let B (i : A) : Set ℝ := {x | ∃ w ∈ language σ s, 0 < w.length ∧
    x = (num i w - C) / w.length}
  have ne (i : A) : (B i).Nonempty := by
    obtain ⟨w, hw, hl⟩ := h.exact_length s 1
    exact ⟨_, w, hw, by omega, rfl⟩
  have bound (i : A) (v : List A) (hv : v ∈ language σ s) (hl : 0 < v.length) :
      ∀ x ∈ B i, x ≤ (num i v + C) / v.length := by
    rintro _ ⟨w, hw, hw', rfl⟩
    exact (div_le_div_iff₀ (by exact_mod_cast hw' : (0:ℝ) < w.length)
      (by exact_mod_cast hl : (0:ℝ) < v.length)).mpr (h.cross hb hw hv i)
  refine ⟨fun i => sSup (B i), fun w hw i => ?_⟩
  by_cases hz : w.length = 0
  · have he := List.length_eq_zero_iff.mp hz
    subst w
    simp [num, counts]
  have hp : 0 < w.length := Nat.pos_of_ne_zero hz
  have hp' : (0 : ℝ) < w.length := by exact_mod_cast hp
  have le := bound i w hw hp
  have h₁ := (le_div_iff₀ hp').mp (csSup_le (ne i) le)
  have h₂ := (div_le_iff₀ hp').mp (le_csSup (show BddAbove (B i) from ⟨_, le⟩)
    (show (num i w - C) / w.length ∈ B i from ⟨w, hw, hp, rfl⟩))
  rw [abs_le]
  constructor <;> linarith

theorem PRIC.large_length (h : PRIC σ n l) (s : ℕ) (D : ℝ) :
    ∃ w ∈ language σ s, D < (w.length : ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt D
  obtain ⟨w, hw, he⟩ := h.exact_length s m
  exact ⟨w, hw, he.symm ▸ hm⟩

theorem PRIC.rigidity (h : PRIC σ n l) {c B : ℝ}
    (hh : ∀ w ∈ language σ s, (w.length : ℝ) * c ≤ B) : c ≤ 0 := by
  by_contra! hc
  obtain ⟨w, hw, hl⟩ := h.large_length s (B / c)
  exact (not_lt.mpr (hh w hw)) ((div_lt_iff₀ hc).mp hl)

theorem PRIC.freq_unique (h : PRIC σ n l) {f g : A → ℝ}
    (hf : Frequencies σ s f) (hg : Frequencies σ s g) : f = g := by
  obtain ⟨D, hd⟩ := hf
  obtain ⟨E, he⟩ := hg
  funext i
  apply le_antisymm <;> apply sub_nonpos.mp <;>
    apply h.rigidity (s := s) (B := D+E) <;> intro w hw <;>
    linarith [(abs_le.mp (hd w hw i)).1, (abs_le.mp (hd w hw i)).2,
      (abs_le.mp (he w hw i)).1, (abs_le.mp (he w hw i)).2]

theorem PRIC.freq_nonneg (h : PRIC σ n l) {f : A → ℝ}
    (hf : Frequencies σ s f) (i : A) : 0 ≤ f i := by
  obtain ⟨D, hd⟩ := hf
  apply neg_nonpos.mp
  apply h.rigidity (s := s) (B := D)
  intro w hw
  linarith [(abs_le.mp (hd w hw i)).2, num_nonneg i w]

theorem PRIC.freq_sum (h : PRIC σ n l) {f : A → ℝ}
    (hf : Frequencies σ s f) : ∑ i, f i = 1 := by
  obtain ⟨D, hd⟩ := hf
  have he (w : List A) (hw : w ∈ language σ s) :
      |(w.length : ℝ) - w.length * ∑ i, f i| ≤ ∑ _ : A, D := by
    have hc : ∑ i, num i w = (w.length : ℝ) := by
      unfold num
      exact_mod_cast sum_counts w
    rw [← hc, hc]
    conv => lhs; arg 1; lhs; rw [← hc]
    rw [mul_sum, ← sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hd w hw i)
  apply le_antisymm <;> apply sub_nonpos.mp <;>
    apply h.rigidity (s := s) (B := ∑ _ : A, D) <;> intro w hw <;>
    linarith [(abs_le.mp (he w hw)).1, (abs_le.mp (he w hw)).2]

end Price.Directive
