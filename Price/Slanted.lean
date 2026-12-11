import Price.LimitSystem

/-! # Reorienting the prism along a fixed positive height row -/
open Matrix Filter Topology Set MeasureTheory Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A]

def castVec (z : A → ℤ) : A → ℝ := fun i => (z i : ℝ)
def hor (u : A → ℝ) := ∑ a, u a
def proj (f u : A → ℝ) := u - hor u • f

theorem hor_add (u v : A → ℝ) : hor (u+v) = hor u + hor v := by
  simp only [hor,Pi.add_apply,sum_add_distrib]

theorem hor_scale (a : ℝ) (v : A → ℝ) : hor (a • v) = a * hor v := by
  simp only [hor,Pi.smul_apply,smul_eq_mul,mul_sum]

theorem proj_add (f u v : A → ℝ) : proj f (u+v) = proj f u + proj f v := by
  rw [proj,proj,proj,hor_add,add_smul]
  abel

theorem proj_parallel (f v : A → ℝ) (hf : hor f = 1) (t : ℝ) :
    proj f (v + t • f) = proj f v := by
  rw [proj_add,show proj f (t • f) = t • f - hor (t • f) • f from rfl,hor_scale,hf,mul_one,sub_self,add_zero]

theorem proj_z (f : A → ℝ) (z : A → ℤ) : proj f (castVec z) = piVec f z := rfl

def correction (f g : A → ℝ) (c : ℝ) (i : A) : ℝ := (-c - g i) / (g ⬝ᵥ f)

theorem correction_dot (f g : A → ℝ) (c : ℝ) (v : A → ℝ) :
    correction f g c ⬝ᵥ v = (-c * hor v - g ⬝ᵥ v) / (g ⬝ᵥ f) := by
  unfold dotProduct hor
  rw [mul_sum, ← sum_sub_distrib, Finset.sum_div]
  apply sum_congr rfl
  intro a _
  rw [correction, div_mul_eq_mul_div, sub_mul]
  rfl

variable [DecidableEq A]

def incline (f g : A → ℝ) (c : ℝ) : Matrix A A ℝ :=
  1 + replicateCol Unit f * replicateRow Unit (correction f g c)

theorem incline_det (f g : A → ℝ) (c : ℝ) (hf : hor f = 1) (hg : 0 < g ⬝ᵥ f) :
    (incline f g c).det = -c / (g ⬝ᵥ f) := by
  rw [incline,det_one_add_replicateCol_mul_replicateRow,correction_dot,hf]
  field_simp [hg.ne']
  ring

theorem incline_action (f g : A → ℝ) (c : ℝ) (v : A → ℝ) :
    incline f g c *ᵥ v = v + (correction f g c ⬝ᵥ v) • f := by
  rw [incline,add_mulVec,one_mulVec]
  congr 1
  funext a
  simp only [mulVec, dotProduct, Matrix.mul_apply, replicateCol_apply, replicateRow_apply,
    Fintype.sum_unique, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  ring

theorem incline_height (f g : A → ℝ) (c : ℝ) (v : A → ℝ) (hg : 0 < g ⬝ᵥ f) :
    g ⬝ᵥ (incline f g c *ᵥ v) = -c * hor v := by
  rw [incline_action,dotProduct_add,dotProduct_smul,smul_eq_mul,
    correction_dot,div_mul_cancel₀ _ hg.ne']
  ring

variable [TopologicalSpace A] [DiscreteTopology A] {σ : Seq A} {n l : ℕ → ℕ} {h : PRIC σ n l}

def PRIC.slab (h : PRIC σ n l) (s : ℕ) (g : A → ℝ) (c : ℝ) (i : A) :=
  (incline (h.freq s) g (c * g i)).toLin' '' h.band s i

theorem PRIC.slab_compact (h : PRIC σ n l) (s : ℕ) (g : A → ℝ) (c : ℝ) (i : A) :
    IsCompact (h.slab s g c i) :=
  (h.band_compact s i).image (LinearMap.continuous_of_finiteDimensional _)

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem PRIC.height_pos (h : PRIC σ n l) (s : ℕ) {g : A → ℝ} (hg : ∀ i, 0 < g i) :
    0 < g ⬝ᵥ h.freq s := by
  let _ := h.alphabet
  exact sum_pos (fun i _ => mul_pos (hg i) (h.freq_pos _ _)) univ_nonempty

theorem PRIC.slab_total (h : PRIC σ n l) (s : ℕ) {g : A → ℝ} (hg : ∀ i, 0 < g i)
    {c : ℝ} (hc : 0 < c) :
    ∑ i, volume.real (h.slab s g c i) = c * h.degree := by
  have hgf := h.height_pos s hg
  calc
    _ = ∑ i, ((c * h.degree) / (g ⬝ᵥ h.freq s)) * (g i * h.freq s i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [slab,measureReal_def,Measure.addHaar_image_linearMap,LinearMap.det_toLin',
        ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),
        incline_det _ _ _ (h.freq_sum (h.freq_spec s)) hgf, abs_div, abs_neg,
        abs_of_pos (mul_pos hc (hg i)), abs_of_pos hgf, ← measureReal_def, h.band_volume]
      ring
    _ = _ := by rw [← mul_sum,← dotProduct,div_mul_cancel₀ _ hgf.ne']

theorem PRIC.slab_spec (h : PRIC σ n l) (s : ℕ) {g : A → ℝ} (hg : ∀ i, 0 < g i)
    {c : ℝ} (hc : 0 < c) (i : A) {u : A → ℝ} (hu : u ∈ h.slab s g c i) :
    proj (h.freq s) u ∈ tile (h.freq s) (h.origin s) i ∧
    -(c*g i) ≤ g ⬝ᵥ u ∧ g ⬝ᵥ u ≤ 0 := by
  obtain ⟨v,⟨w,hw,t,ht,hv⟩,rfl⟩ := hu
  have hf : hor (h.freq s) = 1 := h.freq_sum (h.freq_spec _)
  have hw' : hor w = 0 := h.tile_zero_sum _ _ hw
  change proj _ (incline _ _ _ *ᵥ v) ∈ _ ∧ _ ≤ g ⬝ᵥ (incline _ _ _ *ᵥ v) ∧
    g ⬝ᵥ (incline _ _ _ *ᵥ v) ≤ _
  constructor
  · rw [incline_action,proj_parallel _ _ hf,hv,proj_parallel _ _ hf,proj,hw',zero_smul,sub_zero]
    exact hw
  · rw [incline_height _ _ _ _ (h.height_pos s hg),hv,hor_add,hw',hor_scale,hf,zero_add,mul_one]
    exact ⟨by nlinarith [mul_pos hc (hg i),ht.2],
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_pos hc (hg i)).le) ht.1⟩

end Price.Directive
