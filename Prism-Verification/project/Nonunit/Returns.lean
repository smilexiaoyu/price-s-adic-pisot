import Nonunit.Pool
import Mathlib.Analysis.Normed.Group.AddCircle
open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open scoped Topology
noncomputable section
namespace Nonunit

variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

open Price.Directive

def Near (P : ℕ → Prop) : Prop :=
  ∃ (S : Finset UnitAddCircle) (δ : ℝ), 0 < δ ∧
    ∀ k : ℕ, (∀ a ∈ S, ‖k • a‖ < δ) → P k

theorem Near.mono {P Q : ℕ → Prop} (h : Near P) (hl : ∀ k, P k → Q k) : Near Q := by
  obtain ⟨s,r,hr,h⟩ := h
  exact ⟨s,r,hr,fun k hk => hl k (h k hk)⟩

theorem Near.and {P Q : ℕ → Prop} (h : Near P) (g : Near Q) : Near (fun k => P k ∧ Q k) := by
  classical
  obtain ⟨s,r,hr,h⟩ := h
  obtain ⟨t,u,hu,g⟩ := g
  exact ⟨s ∪ t,min r u,lt_min hr hu,fun k hk =>
    ⟨h k (fun a ha => lt_of_lt_of_le (hk a (mem_union_left _ ha)) (min_le_left ..)),
     g k (fun a ha => lt_of_lt_of_le (hk a (mem_union_right _ ha)) (min_le_right ..))⟩⟩

theorem near_round (v : Letter → ℝ) (P : (Letter → ℝ) → Prop)
    (h : ∀ᶠ e in 𝓝 (0 : Letter → ℝ), P e) :
    Near fun k => ∃ z : Population, P ((fun i => (z i : ℝ)) - (k : ℝ) • v) := by
  classical
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨univ.image (fun i => (v i : UnitAddCircle)),δ,hδ,fun k hk =>
    ⟨fun i => round ((k : ℝ) * v i),hs ?_⟩⟩
  rw [Metric.mem_ball,dist_zero_right]
  apply (pi_norm_lt_iff hδ).mpr
  intro i
  have hi := hk _ (mem_image_of_mem _ (mem_univ i))
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, UnitAddCircle.norm_eq] at hi
  simpa only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_sub_comm] using hi

namespace Model
variable (d : Model F)

def Return (m k : ℕ) : Prop :=
  ∃ v : Population, (∑ i, (F.matrix ^ m *ᵥ v) i) = (k : ℤ) ∧
    (∀ i, |piVec d.f v i| ≤ 1) ∧ |d.H (F.matrix ^ m *ᵥ v) - k * d.ρ| ≤ 1

theorem near (m : ℕ) : Near (d.Return m) := by
  let T := (F.matrix ^ m).map (Int.castRingHom ℝ)
  let v := (d.β ^ m)⁻¹ • d.f
  have hv : T *ᵥ v = d.f := by
    have e := map_pow (Int.castRingHom ℝ).mapMatrix F.matrix m
    simp only [RingHom.mapMatrix_apply] at e
    have hf : (F.matrix.map (Int.castRingHom ℝ) ^ m) *ᵥ d.f = d.β ^ m • d.f := by
      clear e
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,d.eig,smul_smul,pow_succ]
    unfold T v
    rw [e,mulVec_smul,hf,inv_smul_smul₀ (pow_ne_zero m d.bpos.ne')]
  let P (e : Letter → ℝ) := |∑ i, (T *ᵥ e) i| < 1 ∧
    (∀ i, |e i - (∑ j, e j) * d.f i| < 1) ∧ |d.ℓ ⬝ᵥ (T *ᵥ e)| < 1
  have hp : ∀ᶠ e in 𝓝 (0 : Letter → ℝ), P e := by
    have ct : Continuous (fun e => T *ᵥ e) := T.toLin'.continuous_of_finiteDimensional
    have ca : Continuous (fun e => |∑ i, (T *ᵥ e) i|) :=
      (continuous_finsetSum _ (fun i _ => (continuous_apply i).comp ct)).abs
    have cb (i : Letter) : Continuous (fun e : Letter → ℝ => |e i - (∑ j, e j) * d.f i|) := by
      fun_prop
    have cc : Continuous (fun e => |d.ℓ ⬝ᵥ (T *ᵥ e)|) :=
      (continuous_finsetSum _ (fun i _ => continuous_const.mul ((continuous_apply i).comp ct))).abs
    exact (ca.continuousAt.eventually_lt continuousAt_const (by simp)).and
      ((eventually_all.mpr fun i => (cb i).continuousAt.eventually_lt continuousAt_const (by simp)).and
        (cc.continuousAt.eventually_lt continuousAt_const (by simp)))
  apply (near_round v P hp).mono
  rintro k ⟨z,ha,hb,hc⟩
  have he : T *ᵥ ((fun i => (z i : ℝ)) - (k : ℝ) • v) =
      (fun i => ((F.matrix ^ m *ᵥ z) i : ℝ)) - (k : ℝ) • d.f := by
    rw [mulVec_sub,mulVec_smul,hv]
    congr 1
    ext i
    simp [T,mulVec,dotProduct]
  rw [he] at ha hc
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
    d.norm,mul_one,← Int.cast_sum] at ha
  refine ⟨z,?_,fun i => ?_,?_⟩
  · have hz : |(∑ i, (F.matrix ^ m *ᵥ z) i) - (k : ℤ)| < 1 := by exact_mod_cast ha
    have := abs_lt.mp hz
    omega
  · have hh := hb i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,v,sum_sub_distrib,← mul_sum,d.norm,mul_one] at hh
    unfold piVec
    convert hh.le using 2
    ring
  · rw [dotProduct_sub,dotProduct_smul,smul_eq_mul] at hc
    rw [H,physicalHeight_eq_int_dot]
    exact hc.le

end Model
end Nonunit
