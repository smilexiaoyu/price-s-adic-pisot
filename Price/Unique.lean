import Price.Occurrence
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Unique ergodicity of the concrete two-sided PRIC shift -/

noncomputable section
open Filter Topology List Set Finset MeasureTheory
namespace Price.Directive

variable {A : Type*} {σ : Seq A} {s : ℕ} {n l : ℕ → ℕ}

/-- The center of the observation window is offset by `r` from each start. -/
private def orbitSum (f : space σ s → ℝ) (r N : ℕ) (x : space σ s) : ℝ :=
  ∑ t ∈ Finset.range N, f (translate (↑(t+r) : ℤ) x)

private theorem orbitSum_add (f : space σ s → ℝ) (r a b : ℕ) (x : space σ s) :
    orbitSum f r (a+b) x = orbitSum f r a x + orbitSum f r b (translate a x) := by
  unfold orbitSum
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [← translate_add]
  congr 2
  push_cast
  omega

private theorem starts_window (x : space σ s) (N : ℕ) : Starts x (window x.val 0 N) := by
  intro i hi
  simpa using window_at x.val 0 N i (by simpa using hi)

variable [TopologicalSpace A]
private theorem sum_bound (f : BoundedContinuousFunction (space σ s) ℝ) (r N : ℕ)
    (x : space σ s) : |orbitSum f r N x| ≤ N * ‖f‖ := by
  unfold orbitSum
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := Finset.range N) fun t _ =>
    (show |f (translate (↑(t+r) : ℤ) x)| ≤ ‖f‖ from f.norm_coe_le_norm _)

variable [Fintype A] [DiscreteTopology A]

/-- Compactness makes the required radius uniform over the entire shift. -/
private theorem window_oscillation (f : BoundedContinuousFunction (space σ s) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ x y : space σ s, (∀ i : ℤ, i.natAbs ≤ r → x.val i = y.val i) →
      |f x - f y| ≤ ε := by
  by_contra! hbad
  choose x y he hd using hbad
  obtain ⟨p, φ, hφ, hp⟩ := CompactSpace.tendsto_subseq (fun r => (x r, y r))
  have hx : Tendsto (fun k => x (φ k)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hp
  have hy : Tendsto (fun k => y (φ k)) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hp
  have hxy : p.1 = p.2 := by
    apply Subtype.ext
    funext i
    have hc : Continuous (fun v : space σ s => v.val i) :=
      (continuous_apply _).comp continuous_subtype_val
    apply tendsto_nhds_unique_of_eventuallyEq (hc.continuousAt.tendsto.comp hx)
      (hc.continuousAt.tendsto.comp hy)
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i.natAbs)] with k hk
    exact he (φ k) i hk
  have ht := (f.continuous.continuousAt.tendsto.comp hx).dist
    (f.continuous.continuousAt.tendsto.comp hy)
  rw [hxy, dist_self] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact (not_lt_of_ge (hd (φ k)).le) hk

omit [Fintype A] [DiscreteTopology A] in
private theorem compare_block (f : BoundedContinuousFunction (space σ s) ℝ)
    {r : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ x y : space σ s, (∀ i : ℤ, i.natAbs ≤ r → x.val i = y.val i) →
      |f x - f y| ≤ ε)
    {w : List A} {x y : space σ s} (hx : Starts x w) (hy : Starts y w)
    (hlen : 2*r ≤ w.length) :
    |orbitSum f r w.length x - orbitSum f r w.length y| ≤
      w.length * ε + (2*r : ℕ) * (2*‖f‖) := by
  let a := w.length - 2*r
  have ha : w.length = a + 2*r := by dsimp [a]; omega
  have hi : |orbitSum f r a x - orbitSum f r a y| ≤ a * ε := by
    unfold orbitSum
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ Finset.range a, ε := by
        apply Finset.sum_le_sum
        intro t ht
        apply hr
        intro i hi
        simp only [translate_apply]
        let j := (i + (↑(t+r) : ℤ)).toNat
        have ht' := Finset.mem_range.mp ht
        have hj : j < w.length := by dsimp [j,a] at *; omega
        have he : (j : ℤ) = i + (↑(t+r) : ℤ) := by dsimp [j]; omega
        exact he ▸ Option.some.inj ((hx j hj).symm.trans (hy j hj))
      _ = _ := by simp
  have bx := sum_bound f r (2*r) (translate a x)
  have by' := sum_bound f r (2*r) (translate a y)
  have hb := abs_sub (orbitSum f r (2*r) (translate a x)) (orbitSum f r (2*r) (translate a y))
  have hle : (a : ℝ) * ε ≤ w.length * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show a ≤ w.length by omega)) hε
  conv_lhs => rw [ha, orbitSum_add, orbitSum_add]
  rw [abs_le] at hi hb ⊢
  have b1 := abs_le.mp bx
  have b2 := abs_le.mp by'
  constructor <;> linarith

variable [DecidableEq A]

/-- A row evaluated on the abelianization of a word. -/
private def rowSum (v : A → ℝ) (u : List A) : ℝ := ∑ j, v j * num j u

omit [TopologicalSpace A] [DiscreteTopology A] in
private theorem rowSum_cons (v : A → ℝ) (a : A) (u : List A) :
    rowSum v (a :: u) = v a + rowSum v u := by
  classical
  change rowSum v ([a] ++ u) = _
  simp only [rowSum, num_append, mul_add, sum_add_distrib]
  congr 1
  simp [num, counts, List.count_singleton, mul_ite]

omit [DiscreteTopology A] in
/-- Concatenation propagates the single-block error in proportion to total length. -/
private theorem compare_concat (f : BoundedContinuousFunction (space σ s) ℝ)
    (r : ℕ) (φ : Rule A) (v : A → ℝ) (δ : ℝ)
    (hv : ∀ (a : A) (x : space σ s), Starts x (φ a) →
      |orbitSum f r (φ a).length x - v a| ≤ (φ a).length * δ)
    (u : List A) (x : space σ s) (hx : Starts x (u.flatMap φ)) :
    |orbitSum f r (u.flatMap φ).length x - rowSum v u| ≤ (u.flatMap φ).length * δ := by
  induction u generalizing x with
  | nil => simp [orbitSum, rowSum, num, counts]
  | cons a u ih =>
    rw [flatMap_cons] at hx ⊢
    rw [length_append, orbitSum_add, rowSum_cons, Nat.cast_add]
    have h1 := hv a x hx.take_left
    have h2 := ih _ hx.after_left
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith

omit [TopologicalSpace A] [DiscreteTopology A] in
/-- At a fixed level, letter discrepancy controls every real row of block weights,
after normalization by the frequency-weighted block length. -/
private theorem row_discrepancy (h : PRIC σ n l) (s m : ℕ) (v : A → ℝ) :
    ∃ c C : ℝ, ∀ u ∈ language σ (s+m),
      |rowSum v u - (u.flatMap (block σ s m)).length * c| ≤ C := by
  let φ := block σ s m
  let f := h.freq (s+m)
  have hf : Frequencies σ (s+m) f := h.freq_spec _
  let c := (∑ i, v i * f i) / scale φ f
  let b (i : A) := v i - (φ i).length * c
  have hz : ∑ i, b i * f i = 0 := by
    simp only [b, sub_mul, sum_sub_distrib]
    have he : ∑ i, (φ i).length * c * f i = scale φ f * c := by
      unfold scale
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    rw [he]
    dsimp only [c]
    rw [mul_div_cancel₀ _ (h.scale_pos m hf).ne', sub_self]
  obtain ⟨D,hD⟩ := hf
  refine ⟨c, ∑ i, |b i| * D, fun u hu => ?_⟩
  have he : rowSum v u - (u.flatMap φ).length * c =
      ∑ i, b i * (num i u - u.length * f i) := by
    calc
      _ = (∑ i, b i * num i u) - u.length * (∑ i, b i * f i) := by
        rw [hz, mul_zero, sub_zero, len_flat, sum_mul, rowSum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by unfold b; ring
      _ = _ := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
  change |rowSum v u - (u.flatMap φ).length * c| ≤ _
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hD u hu i) (abs_nonneg _)

omit [Fintype A] [DecidableEq A] [DiscreteTopology A] in
private theorem sum_end_bound (f : BoundedContinuousFunction (space σ s) ℝ)
    (r : ℕ) {N K : ℕ} (hN : N ≤ K) (c : ℝ) (x : space σ s) :
    |orbitSum f r N x - N*c| ≤ K * (‖f‖ + |c|) := by
  calc
    _ ≤ |orbitSum f r N x| + |(N:ℝ)*c| := abs_sub _ _
    _ ≤ N * (‖f‖ + |c|) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N), mul_add]
      exact add_le_add (sum_bound f r N x) le_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity)

/-- Up to an additive constant and an arbitrarily small linear error, every
orbit segment has the same weighted sum per unit length. -/
private theorem approx_orbitSum (h : PRIC σ n l) (s : ℕ)
    (f : BoundedContinuousFunction (space σ s) ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (c C : ℝ), ∀ (N : ℕ) (x : space σ s),
      |orbitSum f r N x - N*c| ≤ C + N*(2*ε) := by
  obtain ⟨r,hr⟩ := window_oscillation f hε
  obtain ⟨D,hD⟩ := exists_nat_gt (((2*r : ℕ) : ℝ) * (2*‖f‖) / ε)
  obtain ⟨m,hm⟩ := (h.growth s (2*r+D)).exists
  let φ := block σ s m
  have hlegal (a : A) : φ a ∈ language σ s := ⟨m, a, List.infix_rfl⟩
  choose z hz using fun a => h.starts s (hlegal a)
  let v (a : A) := orbitSum f r (φ a).length (z a)
  have hv (a : A) (x : space σ s) (hx : Starts x (φ a)) :
      |orbitSum f r (φ a).length x - v a| ≤ (φ a).length * (2*ε) := by
    have hl : 2*r+D ≤ (φ a).length := hm a
    have hd' : (D : ℝ) ≤ (φ a).length := by exact_mod_cast (show D ≤ (φ a).length by omega)
    have hbound := compare_block f hε.le hr hx (hz a) (by omega)
    dsimp only [v]
    linarith [mul_le_mul_of_nonneg_right hd' hε.le, (div_lt_iff₀ hε).mp hD]
  obtain ⟨c,C,hC⟩ := row_discrepancy h s m v
  obtain ⟨K,hK⟩ := h.decompose s m
  refine ⟨r, c, C + 2*K*(‖f‖ + |c|), fun N x => ?_⟩
  obtain ⟨p,u,q,hu,hp,hq,hw⟩ := hK _ (x.property 0 N)
  let mid := u.flatMap φ
  have hw' : window x.val 0 N = p ++ (mid ++ q) := hw.trans (List.append_assoc ..)
  have hN : N = p.length + (mid.length + q.length) := by
    simpa only [length_window, length_append] using congrArg List.length hw'
  have hstart := starts_window x N
  rw [hw'] at hstart
  let y := translate p.length x
  have hy : Starts y mid := hstart.after_left.take_left
  have hmid := compare_concat f r φ v (2*ε) hv u y hy
  have hrow := hC u hu
  change |orbitSum f r mid.length y - rowSum v u| ≤ mid.length * (2*ε) at hmid
  change |rowSum v u - mid.length*c| ≤ C at hrow
  have h1 := sum_end_bound f r hp c x
  have h2 := sum_end_bound f r hq c (translate mid.length y)
  have hle : (mid.length : ℝ) * (2*ε) ≤ N * (2*ε) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show mid.length ≤ N by omega)) (by positivity)
  have hsum : orbitSum f r N x = orbitSum f r p.length x + (orbitSum f r mid.length y +
      orbitSum f r q.length (translate mid.length y)) := by
    rw [hN, orbitSum_add, orbitSum_add]
  have hNc : (N:ℝ)*c = p.length*c + mid.length*c + q.length*c := by
    rw [hN]
    push_cast
    ring
  rw [hsum,hNc,abs_le]
  rw [abs_le] at h1 h2 hmid hrow
  constructor <;> linarith

variable [MeasurableSpace A] [BorelSpace A]

omit [DecidableEq A] in
private theorem integrate_orbitSum {μ : Measure (space σ s)} [IsProbabilityMeasure μ]
    (hp : MeasurePreserving (shift σ s) μ μ)
    (f : BoundedContinuousFunction (space σ s) ℝ) (r N : ℕ) :
    ∫ x, orbitSum f r N x ∂μ = N * ∫ x, f x ∂μ := by
  have hi (k : ℕ) : Integrable (fun x : space σ s => f (translate k x)) μ :=
    (f.continuous.comp (continuous_translate _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (k : ℕ) : (∫ x, f (translate k x) ∂μ) = ∫ x, f x ∂μ := by
    simp_rw [← shift_iterate]
    calc
      _ = ∫ x, f x ∂(μ.map ((shift σ s)^[k])) :=
        (integral_map (hp.iterate k).measurable.aemeasurable
          f.continuous.aestronglyMeasurable).symm
      _ = _ := by rw [(hp.iterate k).map_eq]
  unfold orbitSum
  rw [integral_finsetSum _ (fun t _ => hi (t+r))]
  simp_rw [he]
  simp

private theorem invariant_integral_eq (h : PRIC σ n l) (s : ℕ)
    {μ ν : Measure (space σ s)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : MeasurePreserving (shift σ s) μ μ) (hq : MeasurePreserving (shift σ s) ν ν)
    (f : BoundedContinuousFunction (space σ s) ℝ) :
    ∫ x, f x ∂μ = ∫ x, f x ∂ν := by
  by_contra hne
  let d := |(∫ x, f x ∂μ) - ∫ x, f x ∂ν|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨r,c,C,hC⟩ := approx_orbitSum h s f (show 0 < d / 8 by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt (max 0 (4*C/d))
  have hpos : 0 < (N:ℝ) := (le_max_left _ _).trans_lt hN
  have hsmall := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hN)
  have bound (ρ : Measure (space σ s)) [IsProbabilityMeasure ρ]
      (hinv : MeasurePreserving (shift σ s) ρ ρ) :
      |N * (∫ x, f x ∂ρ) - N*c| ≤ C + N*(2*(d/8)) := by
    have hi : Integrable (orbitSum f r N) ρ := by
      apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
      exact continuous_finsetSum _ fun t _ => f.continuous.comp (continuous_translate _ _ _)
    have hb := norm_integral_le_of_norm_le_const (μ := ρ)
      (f := fun x => orbitSum f r N x - N*c) (Eventually.of_forall (hC N))
    simpa only [integral_sub hi (integrable_const _), integral_const,
      probReal_univ, one_smul, Real.norm_eq_abs, mul_one,
      integrate_orbitSum hinv f r N] using hb
  have h1 := bound μ hp
  have h2 := bound ν hq
  have ht : (N:ℝ)*d ≤ |N * (∫ x, f x ∂μ) - N*c| + |N * (∫ x, f x ∂ν) - N*c| := by
    dsimp only [d]
    conv_lhs => rw [← abs_of_pos hpos, ← abs_mul, mul_sub]
    simpa only [sub_sub_sub_cancel_right] using
      abs_sub (N * (∫ x, f x ∂μ) - N*c) (N * (∫ x, f x ∂ν) - N*c)
  linarith only [ht,h1,h2,hsmall]

/-- The concrete two-sided shift at every level of a PRIC directive sequence
has a unique invariant probability measure. -/
theorem PRIC.unique_ergodic {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] {σ : Seq A} {n l : ℕ → ℕ}
    (h : PRIC σ n l) (s : ℕ) :
    ∃! μ : Measure (space σ s), MeasurePreserving (shift σ s) μ μ ∧ IsProbabilityMeasure μ := by
  have hn : (Set.univ : Set (space σ s)).Nonempty := by
    obtain ⟨x,hx⟩ := h.nonempty s
    exact ⟨⟨x,hx⟩, Set.mem_univ _⟩
  obtain ⟨μ,hp,_,hprob,_⟩ :=
    exists_measurePreserving_probabilityMeasure_of_compact_forwardInvariant
      isCompact_univ hn (shift σ s).continuous.continuousOn (fun _ _ => Set.mem_univ _)
      (shift σ s).continuous.measurable
  refine ⟨μ, ⟨hp,hprob⟩, ?_⟩
  rintro ν ⟨hq,hν⟩
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure (invariant_integral_eq h s hq hp)

end Price.Directive
