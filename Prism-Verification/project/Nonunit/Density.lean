import Nonunit.Fourier
open MeasureTheory Function Filter Finset UnitAddTorus
open scoped Topology
noncomputable section
namespace Nonunit
variable {D E : Type*} [Fintype D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def bump (δ : ℝ) (z : UnitAddTorus D) : ℝ := max 0 (δ - ‖z‖)
def cut (D : Type*) [Fintype D] (δ : ℝ) : C(UnitAddTorus D,ℂ) :=
  ⟨fun z => (bump δ z : ℂ), by unfold bump; fun_prop⟩
def mass (α : UnitAddTorus D) (δ : ℝ) (n : ℕ) :=
  (n : ℝ)⁻¹ * ∑ t ∈ range n, bump δ (t • α)

theorem positive_mass (α : UnitAddTorus D) {δ : ℝ} (hd : 0 < δ) :
    ∃ (M : ℕ) (c : ℝ), 0 < M ∧ 0 < c ∧ ∀ R : ℕ, 0 < R → c ≤ mass α δ (R*M) := by
  obtain ⟨M,hm,hr⟩ := returns α (half_pos hd)
  refine ⟨M,δ/2/M,hm,by positivity,fun R hR => ?_⟩
  unfold mass
  rw [blocks (fun t => bump δ (t • α)),Nat.cast_mul,le_inv_mul_iff₀ (by positivity : (0:ℝ) < R*M)]
  have e : (R:ℝ)*M*(δ/2/M) = ∑ _ ∈ range R, δ/2 := by
    simp only [sum_const,card_range,nsmul_eq_mul]
    field_simp
  rw [e]
  apply sum_le_sum
  intro j _
  obtain ⟨i,hi,h⟩ := hr (j*M)
  apply le_trans _ (single_le_sum (f := fun t => bump δ ((j*M+t) • α))
    (fun t _ => le_max_left _ _) (mem_range.mpr hi))
  exact le_max_of_le_right (by linarith)

theorem localized (U : E →ₗᵢ[ℂ] E) (x : E) (α : UnitAddTorus D) (δ ε : ℝ)
    (h : ∀ n : ℕ, ‖n • α‖ < δ → ‖U^[n] x - x‖ ≤ ε) (N : ℕ) :
    ‖weighted U x α (cut D δ) N - (mass α δ N : ℂ) • x‖ ≤ mass α δ N * ε := by
  unfold weighted mass
  rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum,
    mul_smul,Finset.sum_smul,← smul_sub,← sum_sub_distrib,norm_smul,norm_inv,
    Complex.norm_natCast,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro n _
  change ‖(bump δ (n • α) : ℂ) • U^[n] x - (bump δ (n • α) : ℂ) • x‖ ≤ _
  rw [← smul_sub,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (le_max_left ..)]
  by_cases hn : ‖n • α‖ < δ
  · exact mul_le_mul_of_nonneg_left (h n hn) (le_max_left ..)
  · simp [bump,max_eq_left (sub_nonpos.mpr (le_of_not_gt hn))]

theorem recover [CompleteSpace E] (U : E →ₗᵢ[ℂ] E) (x : E)
    (h : ∀ ε : ℝ, 0 < ε → Near (fun n => ‖U^[n] x - x‖ ≤ ε)) :
    x ∈ (eig U).topologicalClosure := by
  change x ∈ closure (eig U : Set E)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨S,α,δ,hd,hr⟩ := (h _ (half_pos hε)).torus
  obtain ⟨M,c,hm,hc,hg⟩ := positive_mass α hd
  obtain ⟨y,hy,hh⟩ := approx U x α (cut S δ) (c*(ε/2)) (by positivity)
  obtain ⟨R,hR⟩ := eventually_atTop.mp hh
  let n := (R+1)*M
  let b := mass α δ n
  have hb : c ≤ b := hg _ (Nat.succ_pos R)
  have hpos : 0 < b := hc.trans_le hb
  have hn : R ≤ n := by unfold n; nlinarith
  refine ⟨(b : ℂ)⁻¹ • y, (eig U).smul_mem _ hy, ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have hne : (b:ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have he : (b:ℂ)⁻¹ • y - x = (b:ℂ)⁻¹ • (y - (b:ℂ) • x) := by
    rw [smul_sub,inv_smul_smul₀ hne]
  rw [he,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,inv_mul_lt_iff₀ hpos]
  refine lt_of_le_of_lt (tri _ (weighted U x α (cut S δ) n) _) ?_
  rw [norm_sub_rev y]
  have hs : ‖weighted U x α (cut S δ) n - (b:ℂ) • x‖ ≤ b * (ε/2) :=
    localized U x α _ _ hr n
  linarith [hR n hn,mul_le_mul_of_nonneg_right hb (half_pos hε).le]

end Nonunit
