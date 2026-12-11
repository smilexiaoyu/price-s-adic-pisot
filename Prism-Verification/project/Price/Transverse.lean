import Price.FirstOrder
import Price.Flux

/-! # Full transverse rank suffices for the PRICE conjecture -/

open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Append a unit column to the negative transverse moments. -/
def firstMatrix (f : A → ℝ) (C : A → Chain A) (q : A) : Matrix A A ℝ :=
  Matrix.of fun i j => if j = q then (if i = q then 1 else 0) else -transverseMoment f (C j) i

theorem frame_of_moments (F : Inflation (A → ℤ) (Edge A) (Chain A)) (f : A → ℝ)
    (C : A → Chain A) (q : A) (hd : (firstMatrix f C q).det ≠ 0)
    (hc : ∀ j, j ≠ q → boundaryZ (C j) = 0)
    (hs : ∀ j, j ≠ q → Tendsto (fun n => F.mass n (C j)) atTop (𝓝 0)) :
    HasFrame F := by
  let M : Matrix A A (Laurent A) := Matrix.of fun i j =>
    if j = q then edgeTerm 0 q i else C j i
  have hp : M.col q = edgeTerm 0 q := by ext i; simp [M,Matrix.col]
  have hn (j : A) (hj : j ≠ q) : M.col j = C j := by ext i; simp [M,Matrix.col,hj]
  refine ⟨M,q,?_,hp,fun j hj => by rw [hn j hj]; exact ⟨hc j hj,hs j hj⟩⟩
  let t (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  let D (n : ℕ) : Matrix A A ℝ := diagonal fun j => if j = q then 1 else (t n)⁻¹
  apply Price.det_ne_zero_of_scaled_limit M (fun n => specialize (t n)) D _ _ hd
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  by_cases hj : j = q
  · subst j
    have h₁ : monomialZ (0 : A → ℤ) = 1 := rfl
    simp [D,mul_diagonal,M,firstMatrix,edgeTerm,h₁,apply_ite]
  · simpa [D,mul_diagonal,M,firstMatrix,hj,t] using closed_scaled (hc j hj) f i

variable [TopologicalSpace A] [DiscreteTopology A] {σ : Seq A} {n l : ℕ → ℕ} {h : PRIC σ n l}

def FullMoments (L : LimitSystem h) : Prop :=
  ∃ (q : A) (C : A → Chain A), (firstMatrix L.f C q).det ≠ 0 ∧
    ∀ j, j ≠ q → Tendsto (fun r => L.inflation.mass r (C j)) atTop (𝓝 0)

theorem LimitSystem.frame_of_full (L : LimitSystem h) (hf : FullMoments L) :
    HasFrame L.inflation := by
  obtain ⟨q,C,hd,hs⟩ := hf
  exact frame_of_moments L.inflation L.f C q hd (fun j hj => L.boundary_of_slow _ (hs j hj)) hs

theorem LimitSystem.degree_of_full (L : LimitSystem h) (hf : FullMoments L) : h.degree = 1 :=
  L.degree_of_frame (L.frame_of_full hf)

variable [MeasurableSpace A] [BorelSpace A]

theorem reduction_to_moments (hs : ∀ (τ : Seq A) (a b : ℕ → ℕ) (H : PRIC τ a b),
    RecurrentLeft τ a → ∃ L : LimitSystem H, FullMoments L) : PRICEConjecture A := by
  apply reduction_to_frame
  intro τ a b H hE
  obtain ⟨L,hL⟩ := hs τ a b H hE
  exact ⟨L,L.frame_of_full hL⟩

end Price.Directive
