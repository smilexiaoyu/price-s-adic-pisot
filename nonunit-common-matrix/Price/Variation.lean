import Price.Match
import Price.Strip

open Finset
noncomputable section
namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A]

private theorem moment_trace_sum (f : A → ℝ) (S : Finset (Edge A)) :
    transverseMoment f (traceChain S) = ∑ d ∈ S, piVec f d.1 := by
  classical
  funext i
  unfold transverseMoment traceChain
  rw [Finset.sum_apply i S (fun d => piVec f d.1)]
  have eval (j : A) : (∑ d ∈ S, atom d.1 d.2) j = ∑ d ∈ S, atom d.1 d.2 j :=
    Finset.sum_apply j S (fun d => atom d.1 d.2)
  simp_rw [eval, map_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  simp [atom, apply_ite, pairing_single]

private theorem sum_norm_bound {ι V : Type*} [SeminormedAddCommGroup V]
    (S : Finset ι) (g : ι → V) {K : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hcard : S.card ≤ K) (hg : ∀ x ∈ S, ‖g x‖ ≤ C) :
    ‖∑ x ∈ S, g x‖ ≤ (K : ℝ) * C := by
  calc
    _ ≤ ∑ _x ∈ S, C := norm_sum_le_of_le S hg
    _ = (S.card : ℝ) * C := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc

theorem variation (f : A → ℝ) (hf : ‖f‖ ≤ 1) (R : ℝ) (v : A → ℤ) :
    ∃ B : ℝ, ∀ (m : ℤ) (D E : Finset (Edge A)),
    (∀ d ∈ D, ‖piVec f d.1‖ ≤ R ∧ |layerZ d.1| ≤ m) →
    (∀ e ∈ E, ‖piVec f e.1‖ ≤ R ∧ |layerZ e.1| ≤ m) →
    (∀ d ∈ D, |layerZ (d.1 - v)| ≤ m → (d.1 - v,d.2) ∈ E) →
    (∀ e ∈ E, |layerZ (e.1 + v)| ≤ m → (e.1 + v,e.2) ∈ D) →
    ‖transverseMoment f (traceChain E) + (D.card : ℝ) • piVec f v -
        transverseMoment f (traceChain D)‖ ≤ B := by
  classical
  obtain ⟨K, hK⟩ := collar_count f hf R |layerZ v|
  refine ⟨K * |R| + K * (|R| + ‖piVec f v‖), ?_⟩
  intro m D E hD hE hDE hED
  let shift (d : Edge A) : Edge A := (d.1 - v, d.2)
  let p (d : Edge A) := piVec f d.1
  let P := D.filter fun d => shift d ∈ E
  let Q := P.image shift
  have hP : P ⊆ D := filter_subset _ _
  have hQ : Q ⊆ E := by
    intro e he
    obtain ⟨d, hd, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hd).2
  have hinj : Function.Injective shift := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    simpa [shift] using h
  have matched : ∑ e ∈ Q, p e = ∑ d ∈ P, p (shift d) :=
    sum_image hinj.injOn
  have collar {z : ℤ} (hz : |z| ≤ m) (hout : m < |z| + |layerZ v|) :
      |(|z|) - m| ≤ |layerZ v| := by
    rw [abs_of_nonpos (sub_nonpos.mpr hz)]
    omega
  have countD : (D \ P).card ≤ K := by
    apply hK m
    intro d hd
    obtain ⟨hd, hp⟩ := mem_sdiff.mp hd
    obtain ⟨hr, hz⟩ := hD d hd
    refine ⟨hr, collar hz ?_⟩
    have hout : m < |layerZ (d.1 - v)| := lt_of_not_ge fun h =>
      hp (mem_filter.mpr ⟨hd, hDE d hd h⟩)
    rw [layer_sub] at hout
    exact hout.trans_le (abs_sub ..)
  have countE : (E \ Q).card ≤ K := by
    apply hK m
    intro e he
    obtain ⟨he, hq⟩ := mem_sdiff.mp he
    obtain ⟨hr, hz⟩ := hE e he
    refine ⟨hr, collar hz ?_⟩
    have back : shift (e.1 + v, e.2) = e := by simp [shift]
    have hout : m < |layerZ (e.1 + v)| := by
      apply lt_of_not_ge
      intro h
      exact hq (mem_image.mpr ⟨(e.1 + v, e.2),
        mem_filter.mpr ⟨hED e he h, by rw [back]; exact he⟩, back⟩)
    rw [layer_add] at hout
    exact hout.trans_le (abs_add_le ..)
  have shifted : ∑ d ∈ D, p (shift d) =
      (∑ d ∈ D, p d) - (D.card : ℝ) • piVec f v := by
    simp only [p, shift, piVec_sub, sum_sub_distrib, sum_const, Nat.cast_smul_eq_nsmul]
  have cancel : transverseMoment f (traceChain E) + (D.card : ℝ) • piVec f v -
      transverseMoment f (traceChain D) =
      (∑ e ∈ E \ Q, p e) - ∑ d ∈ D \ P, p (shift d) := by
    rw [moment_trace_sum, moment_trace_sum, sum_sdiff_eq_sub hQ, sum_sdiff_eq_sub hP,
      matched, shifted]
    dsimp only [p]
    abel
  rw [cancel]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · apply sum_norm_bound _ _ (abs_nonneg R) countE
    intro e he
    exact (hE e (mem_sdiff.mp he).1).1.trans (le_abs_self R)
  · apply sum_norm_bound _ _ (add_nonneg (abs_nonneg R) (norm_nonneg _)) countD
    intro d hd
    change ‖piVec f (d.1 - v)‖ ≤ _
    rw [piVec_sub]
    exact (norm_sub_le ..).trans
      (add_le_add ((hD d (mem_sdiff.mp hd).1).1.trans (le_abs_self R)) le_rfl)

end Price.Directive
