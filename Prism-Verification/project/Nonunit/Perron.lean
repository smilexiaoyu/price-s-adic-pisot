import Nonunit.Base
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.OverlapCoincidence
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativePerronExistence
open CommonMatrix PaperLib.Pisot.Native Matrix Filter Finset
open scoped Topology
noncomputable section
namespace Nonunit

variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

abbrev B (F : Family Letter I) (w : ℕ → I) (s m : ℕ) : Substitution :=
  Price.Directive.block (F.directive w) s m

theorem pop_eq (u : Word) : population u = Price.Directive.counts u :=
  funext (population_apply_count u)

theorem incB (F : Family Letter I) (w : ℕ → I) (s m : ℕ) :
    incidence (B F w s m) = F.matrix ^ m := by
  rw [← F.mat_eq_pow w s m]
  ext i j
  exact congrFun (pop_eq _) i

theorem primB (h : DataOK F) (w : ℕ → I) (s : ℕ) {m : ℕ} (hm : 0 < m) :
    IsPrimitive (B F w s m) := by
  obtain ⟨p,hp⟩ := eventually_atTop.mp (h.eventually_positive w s)
  refine ⟨p+1, by omega, ?_⟩
  rw [incB, ← pow_mul, ← F.mat_eq_pow w s]
  exact hp _ (by nlinarith)

theorem pisot_power (h : DataOK F) {β : ℝ} (hb : 1 < β)
    (hr : (F.matrix.map (Int.castRingHom ℂ)).charpoly.IsRoot (β : ℂ))
    (w : ℕ → I) (s : ℕ) {m : ℕ} (hm : 0 < m) :
    IsIrreduciblePisot (B F w s m) (β ^ m) := by
  obtain ⟨_, b, _, _, hs⟩ := h.pisot
  have he : (β : ℂ) = (b : ℂ) := (hs _ hr).resolve_right (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hb)]
    exact not_lt.mpr hb.le)
  let M := F.matrix.map (Int.castRingHom ℂ)
  have ht : ∀ x : ℂ, Polynomial.eval₂ (algebraMap ℚ ℂ) x
      (rationalCharpoly (B F w s m)) = 0 ↔ x ∈ spectrum ℂ (M ^ m) := by
    intro x
    unfold rationalCharpoly
    rw [incB]
    change Polynomial.aeval x _ = 0 ↔ _
    rw [← cast_charpoly_root_iff, Matrix.mem_spectrum_iff_isRoot_charpoly]
    have e := map_pow (Int.castRingHom ℂ).mapMatrix F.matrix m
    simp only [RingHom.mapMatrix_apply] at e
    rw [e]
  refine ⟨by rw [rationalCharpoly, incB]; exact h.pisot.pow_irreducible hm,
    one_lt_pow₀ hb hm.ne', (ht _).mpr ?_, ?_⟩
  · rw [Complex.ofReal_pow]
    exact spectrum.pow_mem_pow M m (Matrix.mem_spectrum_of_isRoot_charpoly hr)
  intro z hz hne
  have hz' := (ht z).mp hz
  constructor
  · apply norm_pos_iff.mpr
    rintro rfl
    apply (spectrum.zero_notMem_iff ℂ).mpr _ hz'
    apply IsUnit.pow
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    change ((Int.castRingHom ℂ).mapMatrix F.matrix).det ≠ 0
    rw [← RingHom.map_det]
    change (F.matrix.det : ℂ) ≠ 0
    exact_mod_cast h.nonsingular
  · rw [spectrum.map_pow_of_pos M hm] at hz'
    obtain ⟨x,hx,rfl⟩ := hz'
    rw [norm_pow]
    apply pow_lt_one₀ (norm_nonneg _) _ hm.ne'
    refine (hs x (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hx)).resolve_left fun e => hne ?_
    rw [Complex.ofReal_pow,he,e]

structure Model (F : Family Letter I) where
  ok : DataOK F
  β : ℝ
  hb : 1 < β
  root : (F.matrix.map (Int.castRingHom ℂ)).charpoly.IsRoot (β : ℂ)
  ℓ : Letter → ℝ
  pos : ∀ i, 0 < ℓ i
  push : ∀ z : Population, physicalHeight ℓ (F.matrix *ᵥ z) = β * physicalHeight ℓ z
  f : Letter → ℝ
  norm : ∑ i, f i = 1
  eig : (F.matrix.map (Int.castRingHom ℝ)) *ᵥ f = β • f
  sums : ∀ i j, Summable (fun m => |columnError F.matrix f m i j|)
  D : ℝ
  hd : 0 ≤ D
  disc : ∀ w s, Price.Directive.Discrepancy (F.directive w) s f D

theorem DataOK.model [Fintype I] [Nonempty I] (h : DataOK F) : Nonempty (Model F) := by
  obtain ⟨β,f,hb,hn,he,hs⟩ := h.summable_columns
  obtain ⟨D,hD⟩ := F.uniform_discrepancy_of_summable hs
  have hr : (F.matrix.map (Int.castRingHom ℂ)).charpoly.IsRoot (β : ℂ) := by
    let T : Module.End ℝ (Letter → ℝ) := (F.matrix.map (Int.castRingHom ℝ)).toLin'
    have heig : T.HasEigenvector β f := ⟨Module.End.mem_eigenspace_iff.mpr he, by
      intro hz; simp [hz] at hn⟩
    have he' := (Module.End.hasEigenvalue_iff_isRoot_charpoly T β).mp (Module.End.hasEigenvalue_of_hasEigenvector heig)
    rw [show T = (F.matrix.map (Int.castRingHom ℝ)).toLin' from rfl, Matrix.charpoly_toLin'] at he'
    have em : (F.matrix.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) =
        F.matrix.map (Int.castRingHom ℂ) := by ext; simp
    rw [← em, Matrix.charpoly_map]
    exact Polynomial.IsRoot.map (algebraMap ℝ ℂ) he'
  obtain ⟨a⟩ := ‹Nonempty I›
  let w : ℕ → I := fun _ => a
  obtain ⟨l,hl⟩ := exists_native_perron_length (B F w 0 1) (β ^ 1)
    (primB h w 0 one_pos) (pisot_power h hb hr w 0 one_pos)
  refine ⟨h,β,hb,hr,l,hl.1,?_,f,hn,he,hs,max D 0,le_max_right ..,?_⟩
  · intro z
    have e := physicalHeight_pushPopulation _ _ _ hl z
    change physicalHeight l (incidence _ *ᵥ z) = _ at e
    simpa only [incB,pow_one] using e
  · exact fun w s u hu i => (hD w s u hu i).trans (le_max_left ..)

namespace Model
variable (d : Model F)

abbrev H := physicalHeight d.ℓ

theorem bpos : 0 < d.β := zero_lt_one.trans d.hb

theorem scale (m : ℕ) (z : Population) :
    d.H ((F.matrix ^ m) *ᵥ z) = d.β ^ m * d.H z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, show ∀ z, d.H (F.matrix *ᵥ z) = _ from d.push, ih,
      pow_succ', mul_assoc]

theorem lens (w : ℕ → I) (s m : ℕ) :
    IsPerronLength (B F w s m) (d.β ^ m) d.ℓ := by
  refine ⟨d.pos, fun j => ?_⟩
  have h := d.scale m (Pi.single j 1)
  rw [incB]
  rw [Matrix.mulVec_single_one] at h
  simp [H, physicalHeight_eq_int_dot, dotProduct, Pi.single_apply, mul_ite, -Matrix.transpose_pow] at h
  exact h

theorem size (w : ℕ → I) (s m : ℕ) (i : Letter) :
    d.H (population (B F w s m i)) = d.β ^ m * d.ℓ i := by
  rw [H, physicalHeight_eq_int_dot]
  exact (d.lens w s m).2 i

end Model
end Nonunit
