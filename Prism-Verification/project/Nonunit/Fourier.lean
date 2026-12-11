import Nonunit.Mean
import Nonunit.Bohr
import Mathlib.Analysis.InnerProductSpace.MeanErgodic

open MeasureTheory Function Filter Finset UnitAddTorus
open scoped Topology
noncomputable section
namespace Nonunit
variable {D E : Type*} [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def eig (U : E →ₗᵢ[ℂ] E) := Submodule.span ℂ {x : E | ∃ c : ℂ, U x = c • x}

def weighted (U : E →ₗᵢ[ℂ] E) (x : E) (α : UnitAddTorus D)
    (f : C(UnitAddTorus D,ℂ)) (n : ℕ) : E :=
  (n : ℂ)⁻¹ • ∑ i ∈ range n, f (i • α) • U^[i] x

theorem mono_eval (a : D → ℤ) (α : UnitAddTorus D) (n : ℕ) :
    mFourier a (n • α) = mFourier a α ^ n := by
  induction n with
  | zero => simp [mFourier]
  | succ n ih => rw [succ_nsmul,Price.monomial_add,ih,pow_succ]

theorem mono_limit (U : E →ₗᵢ[ℂ] E) (x : E) (α : UnitAddTorus D) (a : D → ℤ) :
    ∃ y ∈ eig U, Tendsto (weighted U x α (mFourier a)) atTop (𝓝 y) := by
  let c := mFourier a α
  have hc : ‖c‖ = 1 := by
    simp [c,mFourier,norm_prod]
  have hne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; norm_num)
  let V : E →L[ℂ] E := c • U.toContinuousLinearMap
  have hv : ‖V‖ ≤ 1 := by
    rw [show V = c • U.toContinuousLinearMap from rfl,norm_smul,hc,one_mul]
    exact U.norm_toContinuousLinearMap_le
  let K := V.eqLocus (1 : E →L[ℂ] E)
  let y := K.orthogonalProjectionOnto x
  have he : c • U y.val = y.val := y.property
  refine ⟨y.val,Submodule.subset_span ⟨c⁻¹,?_⟩,?_⟩
  · exact (inv_smul_eq_iff₀ hne).mpr he.symm |>.symm
  have hi (i : ℕ) : V^[i] x = mFourier a (i • α) • U^[i] x := by
    rw [mono_eval]
    change V^[i] x = c ^ i • U^[i] x
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply',iterate_succ_apply' U,ih]
      change c • U (c ^ i • _) = _
      rw [map_smul,smul_smul,pow_succ']
  apply (V.tendsto_birkhoffAverage_orthogonalProjection hv x).congr
  intro n
  simp only [birkhoffAverage,birkhoffSum,id_eq,hi,weighted]

theorem poly_limit (U : E →ₗᵢ[ℂ] E) (x : E) (α : UnitAddTorus D)
    {f : C(UnitAddTorus D,ℂ)} (hf : f ∈ Submodule.span ℂ (Set.range mFourier)) :
    ∃ y ∈ eig U, Tendsto (weighted U x α f) atTop (𝓝 y) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    exact mono_limit U x α a
  | zero =>
    exact ⟨0,(eig U).zero_mem,by
      have h : weighted U x α 0 = fun _ => 0 := by ext; simp [weighted]
      rw [h]; exact tendsto_const_nhds⟩
  | add f g _ _ ih ij =>
    obtain ⟨y,hy,h⟩ := ih
    obtain ⟨z,hz,k⟩ := ij
    refine ⟨_,(eig U).add_mem hy hz,(h.add k).congr fun n => ?_⟩
    simp [weighted,add_smul,sum_add_distrib,smul_add]
  | smul c f _ ih =>
    obtain ⟨y,hy,h⟩ := ih
    refine ⟨_,(eig U).smul_mem c hy,(h.const_smul c).congr fun n => ?_⟩
    simp only [weighted,ContinuousMap.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum]
    rw [smul_comm]

omit [CompleteSpace E] in
theorem iterate_norm (U : E →ₗᵢ[ℂ] E) (x : E) (i : ℕ) : ‖U^[i] x‖ = ‖x‖ := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',U.norm_map,ih]

omit [CompleteSpace E] [Fintype D] in
theorem weighted_bound (U : E →ₗᵢ[ℂ] E) (x : E) (α : UnitAddTorus D)
    (f g : C(UnitAddTorus D,ℂ)) (n : ℕ) (hn : 0 < n) :
    ‖weighted U x α f n - weighted U x α g n‖ ≤ ‖f-g‖ * ‖x‖ := by
  unfold weighted
  rw [← smul_sub,← sum_sub_distrib,norm_smul,norm_inv,Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (show (∑ _ ∈ range n, ‖f-g‖ * ‖x‖) ≤ _ from by simp)
  apply sum_le_sum
  intro i _
  rw [← sub_smul,norm_smul,iterate_norm]
  exact mul_le_mul_of_nonneg_right ((f-g).norm_coe_le_norm _) (norm_nonneg _)

omit [CompleteSpace E] in
omit [InnerProductSpace ℂ E] in
theorem tri (x y z : E) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

theorem approx (U : E →ₗᵢ[ℂ] E) (x : E) (α : UnitAddTorus D)
    (f : C(UnitAddTorus D,ℂ)) (ε : ℝ) (he : 0 < ε) :
    ∃ y ∈ eig U, ∀ᶠ n in atTop, ‖weighted U x α f n - y‖ < ε := by
  have hh : f ∈ closure (↑(Submodule.span ℂ (Set.range (mFourier (d := D)))) :
      Set C(UnitAddTorus D,ℂ)) := by
    rw [← Submodule.topologicalClosure_coe,span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  obtain ⟨g,hg,hfg⟩ := Metric.mem_closure_iff.mp hh (ε/2/(‖x‖+1)) (by positivity)
  obtain ⟨y,hy,ht⟩ := poly_limit U x α hg
  refine ⟨y,hy,?_⟩
  filter_upwards [eventually_gt_atTop 0,Metric.tendsto_nhds.mp ht (ε/2) (half_pos he)] with n hn hs
  rw [dist_eq_norm] at hs hfg
  apply lt_of_le_of_lt (tri _ (weighted U x α g n) _)
  have h := (lt_div_iff₀ (by positivity : 0 < ‖x‖ + 1)).mp hfg
  linarith [norm_nonneg (f-g),weighted_bound U x α f g n hn]
end Nonunit
