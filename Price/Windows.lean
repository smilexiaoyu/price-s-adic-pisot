import Price.Approximate

/-! # A finite record criterion with bounded endpoint errors -/
open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

/-- For a fixed small displacement one can find arbitrarily large samples.
The same endpoint record makes the difference slow. Each sample has one
common mass and one common offset for all translates. -/
def Windows (L : LimitSystem h) (v : A → ℤ) (K : ℕ) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, ∃ (w : ℝ) (x : A → ℝ) (D : Fin (K+1) → Chain A)
    (color : Fin (K+1) → Fin K), n + (1 : ℝ) ≤ w ∧
    (∀ i j, color i = color j → SlowChain L (D i - D j)) ∧
    ∀ i, ‖transverseMoment L.f (D i) + ((i.val : ℝ) * w) • piVec L.f v - x‖ ≤ B

private theorem choose_collision {K : ℕ} (color : Fin (K+1) → Fin K) :
    ∃ i j, j.val < i.val ∧ color i = color j := by
  have hn : ¬Function.Injective color := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  rw [Function.Injective] at hn
  push Not at hn
  obtain ⟨i,j,he,hn⟩ := hn
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hn (Fin.ext h)) with h|h
  · exact ⟨j,i,h,he.symm⟩
  · exact ⟨i,j,h,he⟩

theorem Windows.approximates {L : LimitSystem h} {v : A → ℤ} {K : ℕ}
    (hw : Windows L v K) : Approximates L v := by
  obtain ⟨B,hB⟩ := hw
  have hp (n : ℕ) : ∃ C : Chain A, SlowChain L C ∧
      dist (-transverseMoment L.f C) (piVec L.f v) ≤ (1 / (n + 1 : ℝ)) * (B+B) := by
    obtain ⟨w,x,D,color,hwn,hs,he⟩ := hB n
    obtain ⟨i,j,hij,hcol⟩ := choose_collision color
    let c := (i.val : ℝ) * w - (j.val : ℝ) * w
    have hwpos : 0 < w := lt_of_lt_of_le (by positivity) hwn
    have hc : n + (1:ℝ) ≤ c := by
      have h' : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hij
      dsimp [c]
      nlinarith
    have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hc
    let E (t : Fin (K+1)) := transverseMoment L.f (D t) +
      ((t.val : ℝ) * w) • piVec L.f v - x
    have hb : ‖E i - E j‖ ≤ B+B := (norm_sub_le ..).trans (add_le_add (he i) (he j))
    refine ⟨c⁻¹ • (D i - D j),(hs i j hcol).smul _,?_⟩
    have hz : -transverseMoment L.f (c⁻¹ • (D i - D j)) - piVec L.f v =
        -(c⁻¹ • (E i - E j)) := by
      rw [transverse_smul,transverse_sub]
      have hE : E i - E j = (transverseMoment L.f (D i) - transverseMoment L.f (D j)) +
          c • piVec L.f v := by
        dsimp [E,c]
        rw [sub_smul]
        abel
      rw [hE,smul_add,inv_smul_smul₀ hcpos.ne']
      abel
    rw [dist_eq_norm,hz,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hcpos),one_div]
    exact mul_le_mul (inv_anti₀ (by positivity) hc) hb
      (norm_nonneg _) (by positivity)
  choose C hs he using hp
  refine ⟨C,hs,?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (B+B)
  rw [zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => dist_nonneg) he

end Price.Directive
