import Moving.Gaps

open Matrix Finset Price.Directive
noncomputable section
namespace Drift

/-- Uniform constants depend on the generator matrices alone. -/
theorem family_bounds {J : Type*} [Fintype J] [Nonempty J]
    (M : J → Mat) (hg : ∀ j, Good (M j)) :
    ∃ K q, ∀ σ : Drift.Seq, (∀ k, ∃ j, incidence (σ k) = M j) → Bounds σ K q := by
  obtain ⟨K,hK⟩ := Finite.exists_le fun x : J × A => (∑ i, M x.1 i x.2).toNat
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun j => ratio (M j)) univ_nonempty
  refine ⟨K+1,ratio (M a),fun σ he => ⟨?_,?_,?_,by omega,
    (hg a).ratio_pos.le,(hg a).ratio_lt_one,?_⟩⟩
  · intro k i j
    obtain ⟨b,hb⟩ := he k
    rw [hb]
    exact (hg b).pos i j
  · intro k
    obtain ⟨b,hb⟩ := he k
    rw [hb]
    exact (hg b).nz
  · intro k i
    obtain ⟨b,hb⟩ := he k
    have h := hK (b,i)
    change (∑ j, M b j i).toNat ≤ K at h
    rw [← hb] at h
    change (∑ j, counts (σ k i) j).toNat ≤ K at h
    rw [sum_counts,Int.toNat_natCast] at h
    omega
  · intro k
    obtain ⟨b,hb⟩ := he k
    rw [hb]
    intro j
    exact ((hg b).tight_ratio j).trans (mul_le_mul_of_nonneg_right (ha b (mem_univ _))
      (sum_nonneg fun i _ => by exact_mod_cast ((hg b).pos i j).le))

/-- A finite family of strictly positive binary generators. Unimodular
generators are allowed. The directive only specifies the incidence at each step. -/
theorem finite_family {J : Type*} [Finite J] (M : J → Mat)
    (hpos : ∀ b i j, 0 < M b i j) (hnz : ∀ b, (M b).det ≠ 0)
    (hsmall : ∀ b j, |(M b).det| < ∑ i, M b i j)
    (σ : Drift.Seq) (he : ∀ k, ∃ b, incidence (σ k) = M b) :
    Price.PureSystem (Price.Directive.shift σ 0) := by
  let _ := Fintype.ofFinite J
  let _ : Nonempty J := (he 0).nonempty
  obtain ⟨_,_,h⟩ := family_bounds M (fun b => ⟨hpos b,hnz b,hsmall b⟩)
  exact (h σ he).pure

/-- The two-generator nonunit statement with no commutation hypothesis. -/
theorem pair (M N : Mat) (hM : ∀ i j, 0 < M i j) (hN : ∀ i j, 0 < N i j)
    (hd : 1 < |M.det|) (hd' : 1 < |N.det|)
    (hm : ∀ j, |M.det| < ∑ i, M i j) (hn : ∀ j, |N.det| < ∑ i, N i j)
    (σ : Drift.Seq) (he : ∀ k, incidence (σ k) = M ∨ incidence (σ k) = N) :
    Price.PureSystem (Price.Directive.shift σ 0) := by
  let P : Bool → Mat := fun b => if b then N else M
  apply finite_family P _ _ _ σ
  · intro k
    rcases he k with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  · intro b
    cases b
    · exact hM
    · exact hN
  · intro b
    cases b
    · exact abs_pos.mp (zero_lt_one.trans hd)
    · exact abs_pos.mp (zero_lt_one.trans hd')
  · intro b
    cases b
    · exact hm
    · exact hn

end Drift
