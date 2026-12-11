import Price.Balance
import Mathlib.Tactic.FieldSimp
/-! # Transport of bounded letter discrepancy across arbitrary finite blocks -/
open List Finset Filter
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ} {s : ℕ}

def scale (φ : Rule A) (f : A → ℝ) := ∑ i, (φ i).length * f i

def push (φ : Rule A) (f : A → ℝ) (i : A) :=
  (∑ j, num i (φ j) * f j) / scale φ f

theorem num_flat (φ : Rule A) (i : A) (u : List A) :
    num i (u.flatMap φ) = ∑ j, num i (φ j) * num j u := by
  unfold num
  rw [counts_flatMap]
  simp [Matrix.mulVec, dotProduct, incidence]

theorem len_flat (φ : Rule A) (u : List A) :
    ((u.flatMap φ).length : ℝ) = ∑ j, (φ j).length * num j u := by
  have he := congrArg (Int.cast : ℤ → ℝ) (length_flatMap φ u)
  simpa only [Int.cast_natCast, Int.cast_sum, Int.cast_mul, num, mul_comm] using he

omit [Fintype A] in
theorem end_piece (K : ℕ) (i : A) (x : ℝ) (p : List A) (hp : p.length ≤ K) :
    |num i p - p.length * x| ≤ K + K * |x| := by
  have hl : (p.length : ℝ) ≤ K := by exact_mod_cast hp
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (num_nonneg i p), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  exact add_le_add ((num_le _ _).trans hl) (mul_le_mul_of_nonneg_right hl (abs_nonneg _))

theorem PRIC.scale_pos (h : PRIC σ n l) (m : ℕ) {f : A → ℝ}
    (hf : Frequencies σ (s+m) f) : 0 < scale (block σ s m) f := by
  apply lt_of_lt_of_le (zero_lt_one : (0:ℝ) < 1)
  rw [← h.freq_sum hf]
  exact sum_le_sum fun i _ => le_mul_of_one_le_left (h.freq_nonneg hf i)
    (by exact_mod_cast h.nonempty_block s m i)

theorem PRIC.push_freq (h : PRIC σ n l) (m : ℕ) {f : A → ℝ}
    (hf : Frequencies σ (s+m) f) : Frequencies σ s (push (block σ s m) f) := by
  let _ : Nonempty A := h.alphabet
  let φ := block σ s m
  have hpos : 0 < scale φ f := h.scale_pos m hf
  obtain ⟨K, hK⟩ := h.decompose s m
  obtain ⟨D, hD⟩ := hf
  let b (i j : A) := num i (φ j) - (φ j).length * push φ f i
  let bound (i : A) := (∑ j, |b i j| * D) + 2 * ((K : ℝ) + K * |push φ f i|)
  obtain ⟨M, hM⟩ := Finite.exists_le bound
  refine ⟨M, fun w hw i => ?_⟩
  apply le_trans _ (hM i)
  obtain ⟨p, u, q, hu, hp, hq, rfl⟩ := hK w hw
  let y := push φ f i
  have hz : ∑ j, b i j * f j = 0 := by
    simp only [b, sub_mul, sum_sub_distrib]
    have he : ∑ j, (φ j).length * push φ f i * f j = scale φ f * push φ f i := by
      unfold scale
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    rw [he, push, mul_div_cancel₀ _ hpos.ne', sub_self]
  have he : num i (u.flatMap φ) - (u.flatMap φ).length * y =
      ∑ j, b i j * (num j u - (u.length : ℝ) * f j) := by
    calc
      _ = (∑ j, b i j * num j u) - (u.length : ℝ) * (∑ j, b i j * f j) := by
        rw [hz, mul_zero, sub_zero, num_flat, len_flat, sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by unfold b y; ring
      _ = _ := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
  have hmid : |num i (u.flatMap φ) - (u.flatMap φ).length * y| ≤ ∑ j, |b i j| * D := by
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD u hu j) (abs_nonneg _)
  change |num i (p ++ u.flatMap φ ++ q) - (p ++ u.flatMap φ ++ q).length * y| ≤
    (∑ j, |b i j| * D) + 2 * ((K : ℝ) + K * |y|)
  simp only [num_append, length_append, Nat.cast_add]
  have h1 := end_piece K i y p hp
  have h2 := end_piece K i y q hq
  rw [abs_le] at h1 h2 hmid ⊢
  constructor <;> linarith

theorem PRIC.frequencies (h : PRIC σ n l) (s : ℕ) :
    ∃! f, Frequencies σ s f := by
  obtain ⟨C, hb⟩ := h.balanced
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
    (show s ≤ n s + l s from (show s ≤ n s from h.times.id_le s).trans (by omega))
  have hx := hb s
  rw [hm] at hx
  obtain ⟨f, hf⟩ := h.discrepancy_balanced hx
  have hy := h.push_freq (s := s) m (show Frequencies σ (s+m) f from ⟨C, hf⟩)
  exact ⟨_, hy, fun _ hg => h.freq_unique hg hy⟩

def PRIC.freq (h : PRIC σ n l) (s : ℕ) := (h.frequencies s).exists.choose

theorem PRIC.freq_spec (h : PRIC σ n l) (s : ℕ) :
    Frequencies σ s (h.freq s) := (h.frequencies s).exists.choose_spec

theorem PRIC.compatible (h : PRIC σ n l) (s m : ℕ) :
    h.freq s = push (block σ s m) (h.freq (s+m)) :=
  h.freq_unique (h.freq_spec s) (h.push_freq m (h.freq_spec (s+m)))

theorem PRIC.freq_pos (h : PRIC σ n l) (s : ℕ) (i : A) : 0 < h.freq s i := by
  obtain ⟨m, hm⟩ := h.positive_after s
  rw [h.compatible s m, push]
  apply div_pos _ (h.scale_pos m (h.freq_spec (s+m)))
  apply lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1)
  rw [← h.freq_sum (h.freq_spec (s+m))]
  apply Finset.sum_le_sum
  intro j _
  apply le_mul_of_one_le_left (h.freq_nonneg (h.freq_spec (s+m)) j)
  change (1 : ℝ) ≤ (mat σ s m i j : ℝ)
  exact_mod_cast (show (1 : ℤ) ≤ mat σ s m i j from Int.add_one_le_of_lt (hm i j))

theorem PRIC.uniform_endpoints (h : PRIC σ n l) :
    ∃ C : ℕ, ∀ k, Discrepancy σ (n k + l k) (h.freq (n k + l k)) C := by
  obtain ⟨C, hC⟩ := h.balanced
  refine ⟨C, fun k => ?_⟩
  obtain ⟨f, hf⟩ := h.discrepancy_balanced (hC k)
  rw [h.freq_unique (h.freq_spec _) (show Frequencies σ (n k + l k) f from ⟨C, hf⟩)]
  exact hf

end Price.Directive
