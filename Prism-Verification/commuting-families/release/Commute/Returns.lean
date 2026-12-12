import Commute.Estimate
import Nonunit.Returns
open Nonunit (Near near_round)
open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open scoped Topology
noncomputable section
namespace Twin.Frame

variable {n : ℕ} [AlphabetSize n] {J : Type*} {F : Bank Letter J}

open Price.Directive

variable (d : Frame F)

def Return (w : F.Path) (m k : ℕ) : Prop :=
  ∃ v : Population, (∑ i, (F.T w 0 m *ᵥ v) i) = (k : ℤ) ∧
    (∀ i, |piVec d.data.f v i| ≤ 1) ∧ |d.data.H (F.T w 0 m *ᵥ v) - k * d.data.ρ| ≤ 1

theorem near (w : F.Path) (m : ℕ) : Near (d.Return w m) := by
  let T := (F.T w 0 m).map (Int.castRingHom ℝ)
  let v := (F.rate w 0 m)⁻¹ • d.data.f
  have hv : T *ᵥ v = d.data.f := by
    unfold T v
    rw [d.freq,mulVec_smul,F.rate_eig,inv_smul_smul₀ (F.rate_pos w 0 m).ne']
  let P (e : Letter → ℝ) := |∑ i, (T *ᵥ e) i| < 1 ∧
    (∀ i, |e i - (∑ j, e j) * d.data.f i| < 1) ∧ |d.data.ℓ ⬝ᵥ (T *ᵥ e)| < 1
  have hp : ∀ᶠ e in 𝓝 (0 : Letter → ℝ), P e := by
    have ct : Continuous (fun e => T *ᵥ e) := T.toLin'.continuous_of_finiteDimensional
    have ca : Continuous (fun e => |∑ i, (T *ᵥ e) i|) :=
      (continuous_finsetSum _ (fun i _ => (continuous_apply i).comp ct)).abs
    have cb (i : Letter) : Continuous (fun e : Letter → ℝ => |e i - (∑ j, e j) * d.data.f i|) := by
      fun_prop
    have cc : Continuous (fun e => |d.data.ℓ ⬝ᵥ (T *ᵥ e)|) :=
      (continuous_finsetSum _ (fun i _ => continuous_const.mul ((continuous_apply i).comp ct))).abs
    exact (ca.continuousAt.eventually_lt continuousAt_const (by simp)).and
      ((eventually_all.mpr fun i => (cb i).continuousAt.eventually_lt continuousAt_const (by simp)).and
        (cc.continuousAt.eventually_lt continuousAt_const (by simp)))
  apply (near_round v P hp).mono
  rintro k ⟨z,ha,hb,hc⟩
  have he : T *ᵥ ((fun i => (z i : ℝ)) - (k : ℝ) • v) =
      (fun i => ((F.T w 0 m *ᵥ z) i : ℝ)) - (k : ℝ) • d.data.f := by
    rw [mulVec_sub,mulVec_smul,hv]
    congr 1
    ext i
    simp [T,mulVec,dotProduct]
  rw [he] at ha hc
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
    d.data.norm,mul_one,← Int.cast_sum] at ha
  refine ⟨z,?_,fun i => ?_,?_⟩
  · have hz : |(∑ i, (F.T w 0 m *ᵥ z) i) - (k : ℤ)| < 1 := by exact_mod_cast ha
    have := abs_lt.mp hz
    omega
  · have hh := hb i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,v,sum_sub_distrib,← mul_sum,d.data.norm,mul_one] at hh
    unfold piVec
    convert hh.le using 2
    ring
  · rw [dotProduct_sub,dotProduct_smul,smul_eq_mul] at hc
    rw [Nonunit.Model.H,physicalHeight_eq_int_dot]
    exact hc.le

end Twin.Frame
