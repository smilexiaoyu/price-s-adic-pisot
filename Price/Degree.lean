import Price.Cube
import Price.Volume

/-! # From the common ambient volume to the multiplicity obstruction -/
open Matrix Filter Topology Set MeasureTheory
open scoped ENNReal
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A} {n l : ℕ → ℕ} {s : ℕ}

def vertical (p : A) (i : A) : ℝ := if i = p then 1 else 0

def shear (p : A) (f : A → ℝ) : Matrix A A ℝ :=
  1 + replicateCol Unit (vertical p - f) * replicateRow Unit (fun _ : A => (1 : ℝ))

theorem det_shear (p : A) (f : A → ℝ) (hf : ∑ i, f i = 1) : (shear p f).det = 1 := by
  unfold shear
  rw [det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct,vertical,Finset.sum_sub_distrib,hf]

theorem shear_prism (p : A) (f v : A → ℝ) (t : ℝ)
    (hf : ∑ i, f i = 1) (hv : ∑ i, v i = 0) :
    (shear p f) *ᵥ (v + t • f) = v + t • vertical p := by
  have he : ∑ i, (v + t • f) i = t := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hf, hv, zero_add, mul_one]
  let u := v + t • f
  rw [shear, add_mulVec, one_mulVec]
  have h₁ : (replicateCol Unit (vertical p - f) * replicateRow Unit (fun _ : A => (1 : ℝ))) *ᵥ u =
      t • (vertical p - f) := by
    funext i
    simp only [mulVec,dotProduct, Matrix.mul_apply,replicateCol_apply,replicateRow_apply,
      mul_one,Fintype.sum_unique, ← Finset.mul_sum]
    change _ * (∑ j, u j) = _
    rw [show ∑ j, u j = t from he, Pi.smul_apply, smul_eq_mul,mul_comm]
  rw [h₁,smul_sub]
  abel

theorem PRIC.cell_below_prism (h : PRIC σ n l) (x : space σ s) (p i : A) :
    haar (Coord p) (cell p (h.freq s) x i) ≤
      volume (prism (h.freq s) (tile (h.freq s) x i)) := by
  let f := h.freq s
  let K := prism f (tile f x i)
  let T := shear p f
  have hf : ∑ a, f a = 1 := h.freq_sum (h.freq_spec s)
  have hs : dropCoord p ⁻¹' cell p f x i ⊆ torusMap '' (T.toLin' '' K) := by
    rintro y ⟨v,hv,hy⟩
    let b := (AddCircle.equivIco 1 0) (y p - (v p : UnitAddCircle))
    let t := b.val
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨b.property.1,by simpa using b.property.2.le⟩
    have hq : (t : UnitAddCircle) = y p - (v p : UnitAddCircle) := AddCircle.coe_equivIco
    refine ⟨_,⟨v + t • f,⟨v,hv,t,ht,rfl⟩,rfl⟩,?_⟩
    change torusMap ((shear p f) *ᵥ (v + t • f)) = y
    rw [shear_prism p f v t hf (h.tile_zero_sum x i hv)]
    funext a
    change ((v a + t * vertical p a : ℝ) : UnitAddCircle) = y a
    by_cases he : a = p
    · subst a
      rw [vertical,ite_eq_left rfl,mul_one,AddCircle.coe_add,hq,add_sub_cancel]
    · rw [vertical,ite_eq_right he,mul_zero,add_zero]
      exact congrFun hy ⟨a,he⟩
  have hc : MeasurableSet (cell p (h.freq s) x i) :=
    ((h.compact_tile x i).image (continuous_quotient p)).isClosed.measurableSet
  have hh : IsCompact (T.toLin' '' K) :=
    (h.prism_compact x i).image T.toLin'.continuous_of_finiteDimensional
  rw [← (preserving_drop p).measure_preimage hc.nullMeasurableSet]
  apply (measure_mono hs).trans
  apply (haar_image_le hh).trans
  rw [Measure.addHaar_image_linearMap,LinearMap.det_toLin',show T.det = 1 from det_shear _ _ hf,
    abs_one, ENNReal.ofReal_one,one_mul]

variable [TopologicalSpace A] [DiscreteTopology A]

theorem PRIC.mass_below_degree (h : PRIC σ n l) (p : A) :
    cellMass (h.freq 0) (h.origin 0) p ≤ ENNReal.ofReal h.degree := by
  have hF : ∀ i, 0 ≤ volume.real (h.band 0 i) := fun _ => measureReal_nonneg
  rw [degree, ENNReal.ofReal_sum_of_nonneg (fun i _ => hF i)]
  apply Finset.sum_le_sum
  intro i _
  rw [measureReal_def, ENNReal.ofReal_toReal (h.band_compact 0 i).measure_lt_top.ne]
  exact h.cell_below_prism _ p i

theorem PRIC.one_le_degree (h : PRIC σ n l) : 1 ≤ h.degree := by
  obtain ⟨p⟩ := h.alphabet
  have hh := (h.one_le_mass (h.origin 0) p).trans (h.mass_below_degree p)
  by_contra! hn
  apply (not_lt_of_ge hh)
  exact ENNReal.ofReal_lt_one.mpr hn

theorem PRIC.mass_of_degree (h : PRIC σ n l) (hd : h.degree ≤ 1) : UnitMass σ := by
  obtain ⟨p⟩ := h.alphabet
  refine ⟨h.freq 0,h.origin 0,p,h.freq_spec 0,(h.mass_below_degree p).trans ?_⟩
  simpa using ENNReal.ofReal_le_ofReal hd

variable [MeasurableSpace A] [BorelSpace A]

theorem PRIC.realize_of_degree (h : PRIC σ n l) (p : A) (hd : h.degree ≤ 1) :
    Nonempty ((h.coding (h.origin 0) p (h.dense_rotation 0 p)).MeasuredRealization
      (haar (Coord p))) ∧ PisotConclusion σ :=
  h.realize_of_mass (h.origin 0) p ((h.mass_below_degree p).trans
    (by simpa using ENNReal.ofReal_le_ofReal hd))

/-- An explicit sufficient geometric assertion for the full conjecture. -/
theorem reduction_to_degree (upper : ∀ (τ : Seq A) (a b : ℕ → ℕ) (H : PRIC τ a b),
    RecurrentLeft τ a → H.degree ≤ 1) : PRICEConjecture A := by
  apply reduction_to_mass
  rintro τ ⟨a,b,H,hE⟩
  exact H.mass_of_degree (upper τ a b H hE)

end Price.Directive
