import Commute.RatePisot

/-! Transfer the mixed matrix data to the actual, ordered block substitution. -/
open CommonMatrix PaperLib.Pisot.Native Matrix
open Nonunit (Hit Meet pop_eq)
noncomputable section
namespace Twin

variable {n : ℕ} [AlphabetSize n] {J : Type*} (F : Bank Letter J)

abbrev B (w : F.Path) (s m : ℕ) : Substitution :=
  Price.Directive.block (F.directive w) s m

theorem incB (w : F.Path) (s m : ℕ) :
    incidence (B F w s m) = F.T w s m := by
  ext i j
  exact congrFun (pop_eq _) i

theorem Bank.T_add (w : F.Path) (s m k : ℕ) :
    F.T w s (m+k) = F.T w s m * F.T w (s+m) k :=
  Price.Directive.mat_append (F.directive w) s m k

theorem hit_block (w : F.Path) (s m k : ℕ) (i j : Letter) (z : Population) :
    Hit (B F w s (m+k)) i j z ↔
    Meet ((B F w (s+m) k i).flatMap (B F w s m))
      ((B F w (s+m) k j).flatMap (B F w s m))
      (pushPopulation (B F w s m) (pushPopulation (B F w (s+m) k) z)) := by
  have he : pushPopulation (B F w s (m+k)) z =
      pushPopulation (B F w s m) (pushPopulation (B F w (s+m) k) z) := by
    change incidence _ *ᵥ z = incidence _ *ᵥ (incidence _ *ᵥ z)
    rw [incB,incB,incB,F.T_add,mulVec_mulVec]
  unfold Hit
  rw [he]
  simp only [B, Price.Directive.block_append]

/-- One primitive factor suffices, since the complementary product has
nonnegative entries and no zero column. -/
theorem Bank.primB (w : F.Path) (s : ℕ) {m : ℕ} (hm : 0 < m) :
    IsPrimitive (B F w s m) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  let j := (w (s+m)).idx
  obtain ⟨l,_,hl⟩ := F.as_list w s m
  obtain ⟨p,hp,hpos⟩ := (F.ok j).primitive
  have rep (a : ℕ) : ∃ u, F.P l ^ a = F.P u := by
    induction a with
    | zero => exact ⟨[],by simp⟩
    | succ a ih =>
      obtain ⟨u,hu⟩ := ih
      exact ⟨u++l,by rw [pow_succ,hu,F.appP]⟩
  obtain ⟨u,hu⟩ := rep p
  refine ⟨p,hp,?_⟩
  rw [incB,F.T_succ,hl,← (F.swap j l).eq,(F.swap j l).mul_pow,hu]
  exact F.pos_mul _ hpos u

theorem Bank.pisotB (w : F.Path) (s : ℕ) {m : ℕ} (hm : 0 < m) :
    IsIrreduciblePisot (B F w s m) (F.rate w s m) := by
  let G : Family Letter Unit := ⟨fun _ => B F w s m,F.T w s m,fun _ => rfl⟩
  have hpi := F.rate_pisot w s hm
  have hp : Primitive (F.T w s m) := by
    rw [← incB]
    exact F.primB w s hm
  have ok : Nonunit.DataOK G :=
    ⟨(F.ok F.first).letters,hp,Nonunit.det_ne_zero _ hpi,hpi⟩
  have hr : (G.matrix.map (Int.castRingHom ℂ)).charpoly.IsRoot (F.rate w s m : ℂ) := by
    let T : Module.End ℝ (Letter → ℝ) := (G.matrix.map (Int.castRingHom ℝ)).toLin'
    have heig : T.HasEigenvector (F.rate w s m) F.f := by
      refine ⟨Module.End.mem_eigenspace_iff.mpr (F.rate_eig w s m),?_⟩
      obtain ⟨i⟩ := (F.ok F.first).alphabet
      intro e
      exact (freq_pos (F.mdl F.first) i).ne' (congrFun e i)
    have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly T _).mp
      (Module.End.hasEigenvalue_of_hasEigenvector heig)
    rw [show T = (G.matrix.map (Int.castRingHom ℝ)).toLin' from rfl,Matrix.charpoly_toLin'] at he
    have em : (G.matrix.map (Int.castRingHom ℝ)).map (algebraMap ℝ ℂ) =
        G.matrix.map (Int.castRingHom ℂ) := by ext; simp
    rw [← em, Matrix.charpoly_map]
    exact Polynomial.IsRoot.map (algebraMap ℝ ℂ) he
  have h := Nonunit.pisot_power ok (F.rate_gt w s hm) hr (fun _ => ()) 0 one_pos
  simpa only [IsIrreduciblePisot,rationalCharpoly,Nonunit.incB,incB,pow_one,G] using h

end Twin
