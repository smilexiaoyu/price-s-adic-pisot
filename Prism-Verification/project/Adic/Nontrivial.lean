import Adic.Full
open Matrix Filter Finset Function Topology Set
open Price Price.Directive PaperLib.Pisot.Native Nonunit CommonMatrix
noncomputable section
namespace Prism
variable {n : ℕ} [AlphabetSize n] {I : Type*} {F : Family Letter I}

namespace Frame
variable (c : Frame F)

/-- Every prime listed in the decomposition actually contributes. If its component
were zero, the columns of M would span every standard basis vector up to a
multiplier prime to p. Taking determinants rules this out. -/
theorem contributes (p : Prime F) : ∃ y : c.primary p.val, y ≠ 0 := by
  by_contra! h
  let e (j : Letter) : Population := fun i => if i = j then 1 else 0
  have hv (j : Letter) : ∃ b : ℕ, ∃ z : Population, p.val.Coprime b ∧
      b • e j = F.matrix *ᵥ z := by
    have hz : c.residue 1 (c.coord p (c.integer (e j))).val = 0 := by
      rw [h (c.coord p (c.integer (e j)))]; exact map_zero _
    obtain ⟨b,hb,he⟩ := c.leftover p 1 (c.integer (e j)) hz
    have hu : c.phi (castZ (b • e j)) 1 = c.phi (castZ 0) 1 := by
      change c.residue 1 (c.integer (b • e j)) = c.residue 1 (c.integer 0)
      rw [map_nsmul,map_nsmul,he,map_zero,map_zero]
    obtain ⟨z,hz⟩ := (c.remainder _ _ 1).mp hu
    rw [sub_zero,pow_one] at hz
    exact ⟨b,z,hb,hz⟩
  choose b z hb hz using hv
  let N := Matrix.of fun i j => z j i
  have ht : F.matrix * N = Matrix.diagonal (fun i => (b i : ℤ)) := by
    ext i j
    change (F.matrix *ᵥ z j) i = _
    rw [← hz,Pi.smul_apply,Matrix.diagonal_apply,nsmul_eq_mul]
    by_cases he : i = j <;> simp [e,he]
  have hd := congrArg Matrix.det ht
  rw [det_mul,det_diagonal,← Nat.cast_prod] at hd
  have hd' : F.matrix.det.natAbs ∣ ∏ i, b i := by
    have he := congrArg Int.natAbs hd
    rw [Int.natAbs_mul,Int.natAbs_natCast] at he
    exact ⟨_,he.symm⟩
  have hp := Nat.mem_primeFactors.mp p.property
  exact (hp.1.coprime_iff_not_dvd.mp (Nat.coprime_prod_right_iff.mpr (fun j _ => hb j)))
    (dvd_trans hp.2.1 hd')

theorem infinite_component (p : Prime F) : Infinite (c.primary p.val) := by
  obtain ⟨y,hy⟩ := c.contributes p
  have hn (r : ℕ) (hr : 0 < r) (h : r • y = 0) : False := by
    apply hy
    apply Subtype.ext; apply Subtype.ext
    apply c.no_torsion _ y.val.property hr
    intro m
    exact congrArg (fun z : c.primary p.val => z.val.val.val m) h
  apply Infinite.of_injective (fun k : ℕ => k • y)
  intro i j he
  change i • y = j • y at he
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [add_smul] at he
    exact (hn r (by omega) (add_left_cancel (he.symm.trans (add_zero _).symm))).elim
  · exact h
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [add_smul] at he
    exact (hn r (by omega) (add_left_cancel (he.trans (add_zero _).symm))).elim

end Frame
end Prism
