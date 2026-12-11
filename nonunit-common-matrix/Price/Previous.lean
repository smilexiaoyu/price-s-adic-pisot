import Price.Heights
import Price.Cycles
import Price.Moments
import Price.Inflation

/-! # Cycle criterion for normalized nonstationary inflations -/

open Filter Topology

namespace Price

variable {G E ι : Type*} [AddCommGroup G] [Fintype ι] [DecidableEq ι]
  [IsDomain (AddMonoidAlgebra ℝ G)]

local notation "R" => AddMonoidAlgebra ℝ G

/-- If the transverse limit has full rank after adjoining a noncycle,
every finite cycle has vanishing normalized variation. -/
theorem all_cycles_decay (F : Inflation G E (ι → R))
    (S : Submodule R (ι → R))
    (slow : ∀ x, x ∈ S ↔ Tendsto (fun n => F.mass n x) atTop (𝓝 0))
    (B : (ι → R) →ₗ[R] R) (M : Matrix ι ι R) (q : ι)
    (hq : B (M.col q) ≠ 0)
    (hb : ∀ j, j ≠ q → B (M.col j) = 0)
    (hs : ∀ j, j ≠ q → M.col j ∈ S)
    (ev : ℕ → R →+* ℝ) (D : ℕ → Matrix ι ι ℝ) (T : Matrix ι ι ℝ)
    (hlim : Tendsto (fun n => (M.map (ev n)) * D n) atTop (𝓝 T))
    (hT : T.det ≠ 0) (x : ι → R) (hx : B x = 0) :
    Tendsto (fun n => F.mass n x) atTop (𝓝 0) := by
  have sat : ∀ p : R, p ≠ 0 → ∀ y, p • y ∈ S → y ∈ S :=
    fun p hp y hy => (slow y).2 (F.remove_factor p hp y ((slow _).1 hy))
  exact (slow x).1 (cycles_of_scaled_limit S sat B M q hq hb hs ev D T hlim hT
    (show x ∈ LinearMap.ker B from hx))

end Price
