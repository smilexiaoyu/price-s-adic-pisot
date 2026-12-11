import Price.Slanted

open Matrix Filter Topology Set MeasureTheory Finset

namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
  {σ : Seq A} {n l : ℕ → ℕ} {h : PRIC σ n l}

theorem LimitSystem.finite_pool (L : LimitSystem h) {c : ℝ} (hc : 0 < c) :
    ∃ S : Set (A → ℤ), S.Finite ∧ ∀ (r : ℕ) (i j : A) (z : A → ℤ) (x : A → ℝ),
      x ∈ h.slab (L.cut r) L.g c i → castVec z + x ∈ h.slab (L.cut r) L.g c j → z ∈ S := by
  classical
  let _ := h.alphabet
  obtain ⟨R, hR, _⟩ := L.bounded
  obtain ⟨m, _, hm⟩ := univ.exists_min_image L.g univ_nonempty
  let G := ∑ a, L.g a
  have hg (i : A) : L.g i ≤ G :=
    single_le_sum (fun a _ => (L.positive a).le) (mem_univ i)
  have hmin (s : ℕ) : L.g m ≤ L.g ⬝ᵥ h.freq s := calc
    L.g m = L.g m * (∑ a, h.freq s a) := by rw [h.freq_sum (h.freq_spec s), mul_one]
    _ ≤ L.g ⬝ᵥ h.freq s := by
      rw [mul_sum]
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hm a (mem_univ a)) (h.freq_pos s a).le
  let B := R + (c * G + G * R) / L.g m
  have bound (r : ℕ) (i : A) (u : A → ℝ) (hu : u ∈ h.slab (L.cut r) L.g c i) :
      ‖u‖ ≤ B := by
    let f := h.freq (L.cut r)
    let p := proj f u
    obtain ⟨hp, hlo, hhi⟩ := h.slab_spec _ L.positive hc i hu
    have hpR : ‖p‖ ≤ R :=
      hR r i p ⟨p, hp, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hdot : |L.g ⬝ᵥ p| ≤ G * R := calc
      _ ≤ ∑ a, |L.g a * p a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, L.g a * R := by
        apply sum_le_sum
        intro a _
        rw [abs_mul, abs_of_pos (L.positive a)]
        exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm p a).trans hpR) (L.positive a).le
      _ = G * R := (sum_mul _ _ _).symm
    have huheight : |L.g ⬝ᵥ u| ≤ c * G := by
      rw [abs_of_nonpos hhi]
      linarith [mul_le_mul_of_nonneg_left (hg i) hc.le]
    have he : hor u * (L.g ⬝ᵥ f) = L.g ⬝ᵥ u - L.g ⬝ᵥ p := by
      dsimp only [p, proj]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
      ring
    have ht : |hor u| ≤ (c * G + G * R) / L.g m := by
      apply (le_div_iff₀ (L.positive m)).2
      calc
        _ ≤ |hor u| * (L.g ⬝ᵥ f) := mul_le_mul_of_nonneg_left (hmin _) (abs_nonneg _)
        _ = |L.g ⬝ᵥ u - L.g ⬝ᵥ p| := by
          rw [← he, abs_mul, abs_of_pos (h.height_pos _ L.positive)]
        _ ≤ _ := (abs_sub _ _).trans (add_le_add huheight hdot)
    calc
      ‖u‖ = ‖p + hor u • f‖ := by rw [show p + hor u • f = u from sub_add_cancel ..]
      _ ≤ ‖p‖ + ‖hor u • f‖ := norm_add_le _ _
      _ ≤ B := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hpR ((mul_le_of_le_one_right (abs_nonneg _) (h.freq_norm _)).trans ht)
  obtain ⟨N, hN⟩ := exists_int_ge (B + B)
  refine ⟨Set.univ.pi (fun _ : A => Set.Icc (-N) N), Set.Finite.pi (fun _ => Set.finite_Icc _ _), ?_⟩
  intro r i j z x hx hy a _
  have hz : (z a : ℝ) = (castVec z + x) a - x a := by simp [castVec]
  have habs : |(z a : ℝ)| ≤ (N : ℝ) := calc
    _ = |(castVec z + x) a - x a| := congrArg abs hz
    _ ≤ _ := abs_sub _ _
    _ ≤ B + B := add_le_add ((norm_le_pi_norm _ a).trans (bound r j _ hy))
      ((norm_le_pi_norm _ a).trans (bound r i _ hx))
    _ ≤ _ := hN
  exact abs_le.mp (by exact_mod_cast habs : |z a| ≤ N)

end Price.Directive
