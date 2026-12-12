import Higher.Frequencies
import Higher.Normalize
import Nonunit.Returns

/-! Integer returns at an actual level cut. A Bohr approximation of the
rescaled tail frequency gives exactly the requested bottom word length. -/
open Nonunit (Near near_round)
open Matrix Filter Finset Price.Directive
open PaperLib.Pisot.Native hiding block incidence
open scoped Topology
noncomputable section
namespace Sadic
variable {d : ℕ} [AlphabetSize d]

def Return (σ : Sadic.Seq d) (f : ℕ → Vec d) (m k : ℕ) : Prop :=
  ∃ v : Fin d → ℤ, (∑ i, (mat σ 0 m *ᵥ v) i) = (k : ℤ) ∧
    ∀ i, |piVec (f m) v i| ≤ 1

theorem near {σ : Sadic.Seq d} (f : ℕ → Vec d) (hn : ∀ t, normed (f t))
    (he : ∀ t, between (incidence (σ t)) (f t) (f (t+1))) (m : ℕ) :
    Near (Return σ f m) := by
  obtain ⟨r,hr,hT⟩ := between_block f he 0 m
  rw [zero_add] at hT
  let T := (mat σ 0 m).map (Int.castRingHom ℝ)
  let v := r⁻¹ • f m
  have hv : T *ᵥ v = f 0 := by
    unfold T v
    rw [mulVec_smul,hT,inv_smul_smul₀ hr.ne']
  let P (e : Vec d) := |∑ i, (T *ᵥ e) i| < 1 ∧
    ∀ i, |e i - (∑ j, e j) * f m i| < 1
  have hp : ∀ᶠ e in 𝓝 (0 : Vec d), P e := by
    have ct : Continuous (fun e => T *ᵥ e) := T.toLin'.continuous_of_finiteDimensional
    have ca : Continuous (fun e => |∑ i, (T *ᵥ e) i|) :=
      (continuous_finsetSum _ (fun i _ => (continuous_apply i).comp ct)).abs
    have cb (i : Fin d) : Continuous (fun e : Vec d => |e i - (∑ j, e j) * f m i|) := by
      fun_prop
    exact (ca.continuousAt.eventually_lt continuousAt_const (by simp)).and
      (eventually_all.mpr fun i => (cb i).continuousAt.eventually_lt continuousAt_const (by simp))
  apply (near_round (n := d) v P hp).mono
  rintro k ⟨z,ha,hb⟩
  have hh : T *ᵥ ((fun i => (z i : ℝ)) - (k : ℝ) • v) =
      (fun i => ((mat σ 0 m *ᵥ z) i : ℝ)) - (k : ℝ) • f 0 := by
    rw [mulVec_sub,mulVec_smul,hv]
    congr 1
    ext i
    simp [T,mulVec,dotProduct]
  rw [hh] at ha
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
    (hn 0).2,mul_one,← Int.cast_sum] at ha
  refine ⟨z,?_,fun i => ?_⟩
  · have hz : |(∑ i, (mat σ 0 m *ᵥ z) i) - (k : ℤ)| < 1 := by exact_mod_cast ha
    have := abs_lt.mp hz
    omega
  · have hu := hb i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,v,sum_sub_distrib,← mul_sum,
      (hn m).2,mul_one] at hu
    unfold piVec
    convert hu.le using 2
    ring

end Sadic


