import Price.Degree
import Price.Nested

/-! # Simultaneous cuts, avoiding every rational hyperplane in the limit -/
open Filter Topology Set MeasureTheory Metric
open scoped symmDiff
noncomputable section
namespace Price.Directive

theorem shrinking {r : ℕ → ℝ} (hr : ∀ i, 0 < r i) :
    ∃ d : ℕ → ℝ, StrictAnti d ∧ (∀ i, 0 < d i) ∧ (∀ i, d i < r i) ∧
      Tendsto d atTop (𝓝 0) := by
  let d : ℕ → ℝ := Nat.rec (r 0 / 2) (fun i x => min (x/2) (r (i+1)/2))
  have hd (i : ℕ) : 0 < d i ∧ d i < r i ∧ d i ≤ d 0 * (1/2)^i := by
    induction i with
    | zero =>
      simp only [pow_zero,mul_one]
      exact ⟨half_pos (hr _),half_lt_self (hr _),le_rfl⟩
    | succ i ih =>
      rw [show d (i+1) = min (d i/2) (r (i+1)/2) from rfl]
      refine ⟨lt_min (half_pos ih.1) (half_pos (hr _)),
        (min_le_right _ _).trans_lt (half_lt_self (hr _)), (min_le_left _ _).trans ?_⟩
      rw [pow_succ, ← mul_assoc]
      linarith [ih.2.2]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (d 0)
  rw [mul_zero] at ht
  refine ⟨d,strictAnti_nat_of_succ_lt fun i => ?_, fun i => (hd i).1,
    fun i => (hd i).2.1, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => (hd i).1.le) (fun i => (hd i).2.2)⟩
  exact (min_le_left _ _).trans_lt (half_lt_self (hd i).1)

theorem telescoping_limit {X : Type*} [MetricSpace X] [CompleteSpace X]
    (x : ℕ → X) (d : ℕ → ℝ) (hd : ∀ i, 0 < d i) (ht : Tendsto d atTop (𝓝 0))
    (hs : ∀ i, dist (x (i+1)) (x i) ≤ d i - d (i+1)) :
    ∃ y, Tendsto x atTop (𝓝 y) ∧ ∀ i, dist y (x i) ≤ d i := by
  have hh (i j : ℕ) (hij : i ≤ j) : dist (x j) (x i) ≤ d i - d j := by
    induction j,hij using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      apply (dist_triangle _ (x k) _).trans
      linarith [hs k]
  have hc : CauchySeq x := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨i,hi⟩ := (ht.eventually_lt_const he).exists
    exact ⟨i,fun j hj => (hh i j hj).trans_lt ((sub_lt_self _ (hd j)).trans hi)⟩
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨y,hy,fun i => ?_⟩
  apply le_of_tendsto (hy.dist (tendsto_const_nhds (x := x i)))
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (hh i j hj).trans (sub_le_self _ (hd j).le)

variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ}

def GenericFreq (f : A → ℝ) : Prop :=
  (∀ i, 0 < f i) ∧ ∑ i, f i = 1 ∧
    ∀ q : A → ℤ, ∑ i, (q i : ℝ) * f i = 0 → q = 0

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem PRIC.avoid (h : PRIC σ n l) :
    ∃ d : ℕ → ℝ, StrictAnti d ∧ (∀ s, 0 < d s) ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ (b : ℕ → ℕ) (f : A → ℝ), StrictMono b →
        Tendsto (fun i => h.freq (b i)) atTop (𝓝 f) →
        (∀ i, dist f (h.freq (b i)) ≤ d (b i)) → GenericFreq f := by
  obtain ⟨q,hq⟩ := exists_surjective_nat (A → ℤ)
  let U (s : ℕ) := {v : A → ℝ | (∀ i, 0 < v i) ∧
    ∀ j : ℕ, j ≤ s → q j ≠ 0 → ∑ i, (q j i : ℝ) * v i ≠ 0}
  have hu (s : ℕ) : U s ∈ 𝓝 (h.freq s) := by
    have hp : ∀ᶠ v in 𝓝 (h.freq s), ∀ a, 0 < v a :=
      eventually_all.mpr fun a =>
        ((continuous_apply a).tendsto _).eventually_const_lt (h.freq_pos s a)
    have hv : ∀ᶠ v in 𝓝 (h.freq s), ∀ j : Fin (s+1), q j.val ≠ 0 →
        ∑ i, (q j.val i : ℝ) * v i ≠ 0 := by
      apply eventually_all.mpr
      intro j
      by_cases hj : q j.val = 0
      · exact Eventually.of_forall fun _ hn => False.elim (hn hj)
      have hc : Continuous (fun v : A → ℝ => ∑ i, (q j.val i : ℝ) * v i) :=
        continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
      exact ((hc.tendsto (h.freq s)).eventually_ne (mt (h.independent s _) hj)).mono
        fun _ he _ => he
    filter_upwards [hp,hv] with v h₁ h₂
    exact ⟨h₁,fun j hj => h₂ ⟨j,by omega⟩⟩
  choose r hr hb using fun s => Metric.mem_nhds_iff.mp (hu s)
  obtain ⟨d,hd,hp,hl,ht⟩ := shrinking hr
  refine ⟨d,hd,hp,ht,?_⟩
  intro b f hm hf he
  have hs (i : ℕ) : f ∈ U (b i) := hb _ (mem_ball.mpr ((he i).trans_lt (hl _)))
  refine ⟨(hs 0).1,?_,?_⟩
  · have hh := tendsto_finsetSum Finset.univ fun i _ => tendsto_pi_nhds.mp hf i
    exact tendsto_nhds_unique_of_eventuallyEq hh tendsto_const_nhds
      (Eventually.of_forall fun _ => h.freq_sum (h.freq_spec _))
  · intro v hv
    obtain ⟨j,rfl⟩ := hq v
    by_contra hn
    exact (hs j).2 j (hm.id_le j) hn hv

/-- Nested cuts for the simultaneous limit. The same cuts control
frequencies, every tile, every prism and the normalized integer heights. -/
theorem PRIC.synchronized (h : PRIC σ n l) :
    ∃ (b φ : ℕ → ℕ) (f g : A → ℝ), b 0 = 0 ∧ StrictMono b ∧ StrictMono φ ∧
      GenericFreq f ∧ Tendsto (fun i => h.freq (b i)) atTop (𝓝 f) ∧
      Tendsto (fun j => ratio (mat σ 0 (b (φ j)))) atTop (𝓝 g) ∧
      (∀ i, 0 < g i) ∧ Function.Injective (fun v : A → ℤ => ∑ i, g i * (v i : ℝ)) ∧
      ∀ j : ℕ, ∀ i, volume.real (h.band (b (j+1)) i ∆ h.band (b j) i) ≤ (1/2 : ℝ)^j ∧
        Mutual ((1/2 : ℝ)^j) (tile (h.freq (b (j+1))) (h.origin (b (j+1))) i)
          (tile (h.freq (b j)) (h.origin (b j)) i) := by
  obtain ⟨d,hd,hp,ht,hu⟩ := h.avoid
  let P (s k : ℕ) :=
    dist (h.freq (n k+s)) (h.freq s) ≤ d s - d (s+1) ∧
    ∀ i, volume.real (h.band (n k+s) i ∆ h.band s i) ≤ (1/2 : ℝ)^s ∧
      Mutual ((1/2 : ℝ)^s) (tile (h.freq (n k+s)) (h.origin (n k+s)) i)
        (tile (h.freq s) (h.origin s) i)
  have hh (s : ℕ) : ∀ᶠ k in atTop, P s k := by
    have he : 0 < (1/2 : ℝ)^s := by positivity
    have ha : ∀ᶠ k in atTop, ∀ i, volume.real (h.band (n k+s) i ∆ h.band s i) < (1/2 : ℝ)^s :=
      eventually_all.mpr fun i => (h.band_return s i).eventually_lt_const he
    filter_upwards [Metric.tendsto_nhds.mp (h.frequency_return s) _
      (sub_pos.mpr (hd (Nat.lt_succ_self s))),ha,h.tile_return s he] with k hk hb hr
    exact ⟨hk.le,fun i => ⟨(hb i).le,hr _ _ (h.origin_spec _) (h.origin_spec _) i⟩⟩
  obtain ⟨b,φ,g,h0,hb,hφ,hs,hg,hg',hinj⟩ := h.faithful_height P hh
  have step (j : ℕ) : dist (h.freq (b (j+1))) (h.freq (b j)) ≤ d (b j) - d (b (j+1)) := by
    obtain ⟨k,hk,_,he⟩ := hs j
    have h₁ := hd.antitone (show b j + 1 ≤ b (j+1) from hb (Nat.lt_succ_self j))
    rw [he] at h₁ ⊢
    exact hk.1.trans (sub_le_sub_left h₁ _)
  obtain ⟨f,hf,hf'⟩ := telescoping_limit (fun j => h.freq (b j)) (d ∘ b)
    (fun i => hp _) (ht.comp hb.tendsto_atTop) step
  refine ⟨b,φ,f,g,h0,hb,hφ,hu b f hb hf hf',hf,hg,hg',hinj,?_⟩
  intro j i
  obtain ⟨k,hk,_,he⟩ := hs j
  rw [he]
  have hx : (1/2 : ℝ)^(b j) ≤ (1/2 : ℝ)^j :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hb.id_le j)
  obtain ⟨ha,ha',hb'⟩ := hk.2 i
  refine ⟨ha.trans hx,?_,?_⟩
  · intro u hv
    obtain ⟨v,hw,hd'⟩ := ha' u hv
    exact ⟨v,hw,hd'.trans hx⟩
  · intro u hv
    obtain ⟨v,hw,hd'⟩ := hb' u hv
    exact ⟨v,hw,hd'.trans hx⟩

end Price.Directive
