import Moving.Basic

/-! Composition of normalized transport along a real ordered block. -/
open Matrix Price.Directive
noncomputable section
namespace Drift

theorem between_block {σ : Seq} (f : ℕ → Vec)
    (he : ∀ t, between (incidence (σ t)) (f t) (f (t+1))) (s m : ℕ) :
    between (mat σ s m) (f s) (f (s+m)) := by
  induction m with
  | zero =>
    refine ⟨1,one_pos,?_⟩
    simp
  | succ m ih =>
    obtain ⟨a,ha,hA⟩ := ih
    obtain ⟨b,hb,hB⟩ := he (s+m)
    have h : mat σ (s+m) 1 = incidence (σ (s+m)) := by
      have hh : block σ (s+m) 1 = σ (s+m) := by funext i; simp [block]
      unfold mat
      rw [hh]
    have ee := map_mul (Int.castRingHom ℝ).mapMatrix (mat σ s m) (incidence (σ (s+m)))
    simp only [RingHom.mapMatrix_apply] at ee
    refine ⟨b*a,mul_pos hb ha,?_⟩
    rw [mat_append,h,ee,← mulVec_mulVec,Nat.add_succ,hB,mulVec_smul,hA,smul_smul]

theorem between.normalization {M : Mat} {f g : Vec} (he : between M f g) (hf : normed f) :
    let y := M.map (Int.castRingHom ℝ) *ᵥ g
    0 < ∑ i, y i ∧ f = (∑ i, y i)⁻¹ • y := by
  dsimp only
  obtain ⟨a,ha,he⟩ := he
  rw [he]
  have hs : ∑ i, (a • f) i = a := by
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hf.2,mul_one]
  rw [hs,inv_smul_smul₀ ha.ne']
  exact ⟨ha,rfl⟩

end Drift
