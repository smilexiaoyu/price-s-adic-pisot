import Nonunit.Mean
import Nonunit.Bohr
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure

open Filter Finset MeasureTheory Function Set
noncomputable section
namespace Nonunit

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {T : X → X}

def total (ht : Continuous T) (f : C(X,ℝ)) (R : ℕ) : C(X,ℝ) :=
  ⟨birkhoffSum T f R,continuous_finsetSum _ fun i _ => f.continuous.comp (ht.iterate i)⟩

theorem slide (ht : Continuous T) (f : C(X,ℝ)) (R i : ℕ) (x : X) :
    |total ht f R (T^[i] x) - total ht f R x| ≤ i * (2 * ‖f‖) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e : total ht f R (T (T^[i] x)) - total ht f R (T^[i] x) =
        f (T^[R] (T^[i] x)) - f (T^[i] x) :=
      birkhoffSum_apply_sub_birkhoffSum T f R _
    have h (z : X) : |f z| ≤ ‖f‖ := f.norm_coe_le_norm z
    rw [iterate_succ_apply',Nat.cast_succ]
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp ih,abs_le.mp (h (T^[R] (T^[i] x))), abs_le.mp (h (T^[i] x))])

omit [CompactSpace X] in
theorem Mean.smooth (ht : Continuous T) (h : Mean T) (f : C(X,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℕ, 0 < R ∧ Near fun k => ∀ x,
      |total ht f R (T^[k] x) - total ht f R x| ≤ R * ε := by
  let g : C(X × X,ℝ) := ⟨fun z => |f z.2 - f z.1|,by fun_prop⟩
  obtain ⟨R,hR,hg⟩ := h g (by simp [g]) ε hε
  refine ⟨R,hR,hg.mono fun k hk x => ?_⟩
  change |(∑ t ∈ range R, f (T^[t] (T^[k] x))) - (∑ t ∈ range R, f (T^[t] x))| ≤ _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (hk x))
  exact sum_le_sum fun t _ => by rw [← iterate_add_apply,add_comm t,iterate_add_apply]; exact le_rfl

theorem Mean.oscillation (ht : Continuous T) (h : Mean T)
    (hd : ∀ x, DenseRange fun n : ℕ => T^[n] x) (f : C(X,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R N : ℕ, 0 < R ∧ 0 < N ∧ ∀ x y,
      |total ht (total ht f R) N y - total ht (total ht f R) N x| ≤ N*(R*ε) := by
  obtain ⟨R,hR, hr⟩ := h.smooth ht f (half_pos hε)
  obtain ⟨M,_,hm⟩ := hr.syndetic
  let g := total ht f R
  have ha : 0 < (R:ℝ)*(ε/2) := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((M:ℝ)*(2*‖g‖)/(R*(ε/2)))
  have hn : 0 < (N:ℝ) := lt_of_le_of_lt (by positivity) hN
  refine ⟨R,N,hR,by exact_mod_cast hn,fun x y => ?_⟩
  have hc : IsClosed {z | |total ht g N z - total ht g N x| ≤ (N:ℝ)*(R*ε)} :=
    isClosed_le ((total ht g N).continuous.sub continuous_const).abs continuous_const
  apply closure_minimal (s := Set.range (fun n : ℕ => T^[n] x)) _ hc (hd x y)
  rintro _ ⟨n,rfl⟩
  obtain ⟨i,hi,hh⟩ := hm n
  have he : |total ht g N (T^[n+i] x) - total ht g N x| ≤ (N:ℝ)*(R*(ε/2)) := by
    change |(∑ t ∈ range N, g (T^[t] (T^[n+i] x))) - (∑ t ∈ range N, g (T^[t] x))| ≤ _
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← card_range N, ← sum_const,card_range]
    apply sum_le_sum
    intro t _
    rw [← iterate_add_apply,add_comm t,iterate_add_apply]
    exact hh _
  have hb := (slide ht g N i (T^[n] x)).trans
    ((mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le : (i:ℝ) ≤ M) (by positivity)).trans
      ((div_lt_iff₀ ha).mp hN).le)
  rw [add_comm n i,iterate_add_apply] at he
  change |total ht g N (T^[n] x) - total ht g N x| ≤ _
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he,abs_le.mp hb])

variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem integral_total (ht : Continuous T) (hm : MeasurePreserving T μ μ)
    (f : C(X,ℝ)) (N : ℕ) :
    ∫ x, total ht f N x ∂μ = (N : ℝ) * ∫ x, f x ∂μ := by
  change (∫ x, ∑ t ∈ range N, f (T^[t] x) ∂μ) = _
  rw [integral_finsetSum (f := fun i x => f (T^[i] x)) (μ := μ) (range N) fun i _ =>
    (f.continuous.comp (ht.iterate i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  have he (t : ℕ) : (∫ x, f (T^[t] x) ∂μ) = ∫ x, f x ∂μ := by
    have H := integral_map (μ := μ) (hm.iterate t).measurable.aemeasurable f.continuous.aestronglyMeasurable
    rw [(hm.iterate t).map_eq] at H
    exact H.symm
  simp [he]

theorem integral_between (hm : MeasurePreserving T μ μ) (hn : MeasurePreserving T ν ν) (ht : Continuous T)
    (f : C(X,ℝ)) {N : ℕ} (hN : 0 < N) (r : ℝ)
    (hb : ∀ x y, |total ht f N y - total ht f N x| ≤ N*r) :
    (∫ x, f x ∂μ) ≤ (∫ x, f x ∂ν) + r := by
  let g := total ht f N
  have hg {a : Measure X} [IsProbabilityMeasure a] : Integrable g a :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : X) : (∫ y, g y ∂μ) ≤ g x + N*r := by
    simpa using integral_mono (μ := μ) hg (integrable_const (g x + N*r))
      (show (g : X → ℝ) ≤ (fun _ => g x + N*r) from fun y => by
        change total ht f N y ≤ total ht f N x + N*r
        linarith [(abs_le.mp (hb x y)).2])
  have hh := integral_mono (μ := ν) (integrable_const (∫ y, g y ∂μ))
    (hg.add (integrable_const (N*r))) (show (fun _ => ∫ y, g y ∂μ) ≤
      ((g : X → ℝ) + fun _ => N*r) from he)
  simp only [Pi.add_apply] at hh
  rw [integral_add hg (integrable_const _)] at hh
  simp only [integral_const,probReal_univ,one_smul,g,integral_total ht hm,integral_total ht hn,
    ← mul_add] at hh
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hN : (0:ℝ) < N)).mp hh

theorem Mean.unique [HasOuterApproxClosed X] (h : Mean T) (ht : Continuous T)
    (hd : ∀ x, DenseRange fun n : ℕ => T^[n] x)
    (hm : MeasurePreserving T μ μ) (hn : MeasurePreserving T ν ν) : μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let u : C(X,ℝ) := ⟨f,f.continuous⟩
  have step (a b : Measure X) [IsProbabilityMeasure a] [IsProbabilityMeasure b]
      (ha : MeasurePreserving T a a) (hb : MeasurePreserving T b b) :
      (∫ x, u x ∂a) ≤ ∫ x, u x ∂b := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨R,N,hR,hN,he⟩ := h.oscillation ht hd u hε
    have hh := integral_between ha hb ht (total ht u R) hN (R * ε) he
    rw [integral_total ht ha,integral_total ht hb,← mul_add] at hh
    exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hR : (0:ℝ)< R)).mp hh
  exact le_antisymm (step μ ν hm hn) (step ν μ hn hm)

end Nonunit
