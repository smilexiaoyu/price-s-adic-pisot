import Price.Occurrence
import Price.Independent

/-! # The common-predecessor graph is connected

A colour constant on every follower set gives an integer-valued coboundary
depending on the present letter alone. Its average vanishes. -/
open Filter List Topology Set
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ} {s : ℕ}

theorem PRIC.row_zero (h : PRIC σ n l) (q : A → ℤ) (B : ℝ)
    (hb : ∀ w ∈ language σ s, |∑ i, (q i : ℝ) * num i w| ≤ B) : q = 0 := by
  obtain ⟨D,hD⟩ := h.freq_spec s
  apply h.independent s
  let K := B + ∑ i, |(q i : ℝ)| * D
  have he (w : List A) (hw : w ∈ language σ s) :
      |(w.length : ℝ) * (∑ i, (q i : ℝ) * h.freq s i)| ≤ K := by
    have hh : (w.length : ℝ) * (∑ i, (q i : ℝ) * h.freq s i) =
        (∑ i, (q i : ℝ) * num i w) - ∑ i, (q i : ℝ) * (num i w - w.length * h.freq s i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hh]
    refine (abs_sub _ _).trans (add_le_add (hb _ hw) ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD w hw i) (abs_nonneg _)
  exact le_antisymm (h.rigidity (s := s) (B := K) fun w hw => (abs_le.mp (he w hw)).2)
    (neg_nonpos.mp (h.rigidity (s := s) (B := K) fun w hw => by
      rw [mul_neg]; exact neg_le.mp (abs_le.mp (he w hw)).1))

theorem row_telescopes (r q : A → ℤ)
    (hr : ∀ i j, [i,j] ∈ language σ s → q i = r j - r i) (x : space σ s) (m : ℕ) :
    ∑ i, (q i : ℝ) * num i (window x.val 0 m) = (r (x.val m) : ℝ) - r (x.val 0) := by
  induction m with
  | zero => simp [num, counts, window]
  | succ m ih =>
    have hp : [x.val m, x.val (m+1)] ∈ language σ s := by
      simpa [window, ofFn_succ] using x.property m 2
    have hx : (q (x.val m) : ℝ) = (r (x.val (m+1)) : ℝ) - r (x.val m) := by
      exact_mod_cast hr _ _ hp
    rw [window_snoc]
    simp only [num_append, mul_add, Finset.sum_add_distrib, ih, Nat.cast_succ]
    have ha (i j : A) : num i [j] = if j = i then 1 else 0 := by
      by_cases he : j = i <;> simp [num, counts, he]
    simp only [ha, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, hx]
    ring

variable [TopologicalSpace A] [DiscreteTopology A]

theorem PRIC.constant_color (h : PRIC σ n l) (s : ℕ) (r : A → ℤ)
    (hc : ∀ i j k, [i,j] ∈ language σ s → [i,k] ∈ language σ s → r j = r k) :
    ∀ a b, r a = r b := by
  have hg (i : A) : ∃ j, [i,j] ∈ language σ s := h.extend (letter_mem σ s i)
  choose g hg using hg
  let q (i : A) := r (g i) - r i
  have hr (i j : A) (he : [i,j] ∈ language σ s) : q i = r j - r i := by
    unfold q
    rw [hc i _ _ (hg i) he]
  obtain ⟨B,hB⟩ := Finite.exists_le (fun i => |(r i : ℝ)|)
  have hq : q = 0 := by
    apply h.row_zero (s := s) q (B+B)
    intro w hw
    obtain ⟨x,hx⟩ := h.starts s hw
    have ht := row_telescopes r q hr x w.length
    rw [hx.window_eq] at ht
    rw [ht]
    exact (abs_sub _ _).trans (add_le_add (hB _) (hB _))
  intro a b
  obtain ⟨x,hx⟩ := h.starts s (letter_mem σ s a)
  have ha : x.val 0 = a := by simpa using (hx 0 (by simp)).symm
  obtain ⟨m,hm⟩ := h.uniform_recurrence s (letter_mem σ s b)
  have hb : b ∈ window x.val 0 m := (hm _ (x.property 0 m) (by simp)).subset (by simp)
  obtain ⟨j,hj⟩ := mem_ofFn.mp hb
  have he := row_telescopes r q hr x j.val
  simp only [hq, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, ha] at he
  change x.val (0 + (j.val : ℤ)) = b at hj
  rw [zero_add] at hj
  rw [hj] at he
  exact_mod_cast (sub_eq_zero.mp he.symm).symm

end Price.Directive
