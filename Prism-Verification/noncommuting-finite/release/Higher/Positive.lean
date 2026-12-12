import Higher.Gaps

open Matrix Finset Price.Directive
open PaperLib.Pisot.Native hiding block incidence
noncomputable section
namespace Sadic
variable {d : ℕ} [AlphabetSize d]

/-- Common constants depend only on the finite set of incidence matrices. -/
theorem family_bounds {J : Type*} [Fintype J] [Nonempty J]
    (M : J → Mat d) (hg : ∀ j, Good (M j)) :
    ∃ K q, ∀ σ : Sadic.Seq d, (∀ k, ∃ j, incidence (σ k) = M j) → Bounds σ K q := by
  classical
  let r (x : J × Letter) : ℝ := (c2norm (M x.1):ℝ) / ∑ i, (M x.1 i x.2:ℝ)
  have hc (x : J × Letter) : 0 < ∑ i, (M x.1 i x.2:ℝ) :=
    sum_pos (fun i _ => by exact_mod_cast (hg x.1).pos i x.2) univ_nonempty
  have hr (x) : 0 ≤ r x := div_nonneg (by exact_mod_cast c2norm_nonneg (M x.1)) (hc x).le
  have hs (x) : r x < 1 := by
    apply (div_lt_one (hc x)).mpr
    exact_mod_cast (hg x.1).small x.2
  obtain ⟨K,hK⟩ := Finite.exists_le fun x : J × Letter => (∑ i, M x.1 i x.2).toNat
  obtain ⟨a,_,ha⟩ := exists_max_image univ r univ_nonempty
  refine ⟨K+1,r a,fun σ he => ⟨?_,?_,?_,by omega,hr a,hs a,?_⟩⟩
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
    exact (div_le_iff₀ (hc (b,j))).mp (ha (b,j) (mem_univ _))

/-- All word orders and switching sequences for a finite positive contracting family. -/
theorem positive_finite_family [Nat.AtLeastTwo d] {J : Type*} [Fintype J] (M : J → Mat d)
    (hg : ∀ b, Good (M b)) (σ : Sadic.Seq d)
    (he : ∀ k, ∃ b, incidence (σ k) = M b) :
    Price.PureSystem (Price.Directive.shift σ 0) := by
  let _ : Nonempty J := (he 0).nonempty
  obtain ⟨_,_,h⟩ := family_bounds M hg
  exact (h σ he).pure

end Sadic



