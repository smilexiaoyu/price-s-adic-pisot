import Price.Transverse

/-! # Producing exact rank using approximate projected directions -/
open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem transverse_sub (f : A → ℝ) (C D : Chain A) :
    transverseMoment f (C-D) = transverseMoment f C - transverseMoment f D := by
  ext i
  simp only [transverseMoment,Pi.sub_apply,map_sub,sum_sub_distrib]

omit [DecidableEq A] in
theorem transverse_smul (f : A → ℝ) (c : ℝ) (C : Chain A) :
    transverseMoment f (c • C) = c • transverseMoment f C := by
  ext i
  simp only [transverseMoment,Pi.smul_apply,map_smul,smul_eq_mul,mul_sum]

variable [TopologicalSpace A] [DiscreteTopology A] {σ : Seq A} {a b : ℕ → ℕ} {h : PRIC σ a b}

def SlowChain (L : LimitSystem h) (C : Chain A) : Prop :=
  Tendsto (fun n => L.inflation.mass n C) atTop (𝓝 0)

theorem SlowChain.smul {L : LimitSystem h} {C : Chain A} (hc : SlowChain L C) (c : ℝ) :
    SlowChain L (c • C) := by
  have ht := (show Tendsto (fun n => L.inflation.mass n C) atTop (𝓝 0) from hc).const_mul |c|
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun n => sum_nonneg fun e _ => abs_nonneg _
  intro n
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (L.inflation.partial_mass n C (L.inflation.supp n (c • C))) (abs_nonneg c))
  simp only [Inflation.mass,L.inflation_real_smul,abs_mul,mul_sum]
  exact le_rfl

/-- Approximate projected directions by negatives of actual slow moments. -/
def Approximates (L : LimitSystem h) (v : A → ℤ) : Prop :=
  ∃ C : ℕ → Chain A, (∀ n, SlowChain L (C n)) ∧
    Tendsto (fun n => -transverseMoment L.f (C n)) atTop (𝓝 (piVec L.f v))

theorem LimitSystem.full_of_approx (L : LimitSystem h) (q : A) (v : A → (A → ℤ))
    (hd : (Matrix.of fun i j => if j = q then (if i = q then (1 : ℝ) else 0) else
      piVec L.f (v j) i).det ≠ 0) (ha : ∀ j, Approximates L (v j)) :
    FullMoments L := by
  choose C hs hl using ha
  let D (n : ℕ) := firstMatrix L.f (fun j => C j n) q
  let M := Matrix.of fun i j => if j = q then (if i = q then (1 : ℝ) else 0) else
      piVec L.f (v j) i
  have ht : Tendsto D atTop (𝓝 M) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases he : j = q
    · simp [D,M,firstMatrix,he]
    · simpa [D,M,firstMatrix,he] using tendsto_pi_nhds.mp (hl j) i
  have hc : Continuous (fun B : Matrix A A ℝ => B.det) := continuous_id.matrix_det
  obtain ⟨n,hn⟩ := (((hc.tendsto M).comp ht).eventually_ne hd).exists
  exact ⟨q, fun j => C j n,hn,fun j _ => hs j n⟩

end Price.Directive
