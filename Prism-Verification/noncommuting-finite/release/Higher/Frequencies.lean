import Higher.Basic

/-! Compatible frequencies by the compactness of a product of probability intervals. -/
open Matrix Price.Directive Set Finset
noncomputable section
namespace Sadic
variable {d : ℕ} [NeZero d]

private def pushR (M : Mat d) (g : Vec d) := M.map (Int.castRingHom ℝ) *ᵥ g

private def agrees (M : Mat d) (f g : Vec d) : Prop :=
  pushR M g = (∑ i, pushR M g i) • f

omit [NeZero d] in
private theorem pushed_pos {M : Mat d} (h : ∀ i j, 0 < M i j) {g : Vec d} (hg : normed g) :
    ∀ i, 0 < pushR M g i := by
  intro i
  have h' (j : Fin d) : (1 : ℝ) ≤ (M i j : ℝ) :=
    by exact_mod_cast (show 1 ≤ M i j from h i j)
  apply lt_of_lt_of_le zero_lt_one
  calc
    (1 : ℝ) = ∑ j, g j := hg.2.symm
    _ ≤ pushR M g i := by
      unfold pushR mulVec dotProduct
      apply sum_le_sum
      intro j _
      exact le_mul_of_one_le_left (hg.1 j) (h' j)

private theorem step_exists {M : Mat d} (h : ∀ i j, 0 < M i j) {g : Vec d} (hg : normed g) :
    ∃ f, normed f ∧ agrees M f g := by
  let s := ∑ i, pushR M g i
  have hs : 0 < s := sum_pos (fun i _ => pushed_pos h hg i) univ_nonempty
  refine ⟨fun i => pushR M g i / s,⟨fun i =>
    (div_pos (pushed_pos h hg i) hs).le,?_⟩,?_⟩
  · rw [← sum_div]
    exact div_self hs.ne'
  · unfold agrees
    funext i
    exact (mul_div_cancel₀ (pushR M g i) hs.ne').symm

private theorem chain (σ : Sadic.Seq d) (h : ∀ k i j, 0 < incidence (σ k) i j) (n : ℕ)
    (g : Vec d) (hg : normed g) :
    ∃ f : ℕ → Vec d, f n = g ∧ (∀ t, normed (f t)) ∧
      ∀ t < n, agrees (incidence (σ t)) (f t) (f (t+1)) := by
  induction n generalizing g with
  | zero => exact ⟨fun _ => g,rfl,fun _ => hg,fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := step_exists (h n) hg
    obtain ⟨f,hf,hn,hc⟩ := ih a ha
    let u := Function.update f (n+1) g
    have hl (t : ℕ) (ht : t ≠ n+1) : u t = f t := Function.update_of_ne ht _ _
    have hr : u (n+1) = g := Function.update_self .. 
    refine ⟨u,hr,fun t => ?_,fun t ht => ?_⟩
    · by_cases e : t = n+1
      · rw [e,hr]; exact hg
      · rw [hl _ e]; exact hn _
    · by_cases e : t = n
      · rw [e,hr,hl n (by omega),hf]; exact he
      · rw [hl t (by omega),hl (t+1) (by omega)]
        exact hc t (by omega)

theorem frequencies (σ : Sadic.Seq d) (h : ∀ k i j, 0 < incidence (σ k) i j) :
    ∃ f : ℕ → Vec d, (∀ k, normed (f k)) ∧
      ∀ k, between (incidence (σ k)) (f k) (f (k+1)) := by
  let C (n : ℕ) : Set (ℕ → Vec d) :=
    {f | ∀ k, normed (f k)} ∩
    {f | ∀ k < n, agrees (incidence (σ k)) (f k) (f (k+1))}
  have hc (n : ℕ) : IsClosed (C n) := by
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro k
      change IsClosed ({f : ℕ → Vec d | ∀ i, 0 ≤ f k i} ∩ {f | ∑ i, f k i = 1})
      apply IsClosed.inter
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i => isClosed_le continuous_const
          ((continuous_apply i).comp (continuous_apply k))
      · exact isClosed_eq (by fun_prop) continuous_const
    · simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro k
      apply isClosed_iInter
      intro _
      have c : Continuous (fun v => pushR (incidence (σ k)) v) :=
        ((incidence (σ k)).map (Int.castRingHom ℝ)).toLin'.continuous_of_finiteDimensional
      have cx : Continuous (fun y : ℕ → Vec d => pushR (incidence (σ k)) (y (k+1))) :=
        c.comp (continuous_apply _)
      have cy : Continuous (fun y : ℕ → Vec d => ∑ i, pushR (incidence (σ k)) (y (k+1)) i) :=
        continuous_finsetSum _ (fun i _ => (continuous_apply i).comp cx)
      exact isClosed_eq cx (cy.smul (continuous_apply k))
  have h0 : IsCompact (C 0) := by
    apply (isCompact_Icc (a := (0 : ℕ → Vec d)) (b := 1)).of_isClosed_subset (hc 0)
    intro f hf
    refine ⟨fun k => (hf.1 k).1,fun k i => ?_⟩
    change f k i ≤ (1 : ℝ)
    rw [← (hf.1 k).2]
    exact single_le_sum (fun j _ => (hf.1 k).1 j) (mem_univ i)
  have hn (n : ℕ) : (C n).Nonempty := by
    obtain ⟨f,_,ha,hb⟩ := chain σ h n (fun _ => (1 / (d:ℝ))) (by
      constructor
      · intro _; positivity
      · simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        exact mul_one_div_cancel (by exact_mod_cast (NeZero.ne d)))
    exact ⟨f,ha,hb⟩
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun _ _ hh => ⟨hh.1,fun t ht => hh.2 t (by omega)⟩) hn h0 hc
  have ha := (mem_iInter.mp hf 0).1
  refine ⟨f,ha,fun k => ⟨∑ i, pushR (incidence (σ k)) (f (k+1)) i,
    sum_pos (fun i _ => pushed_pos (h k) (ha _) i) univ_nonempty,?_⟩⟩
  exact (mem_iInter.mp hf (k+1)).2 k (Nat.lt_succ_self _)

end Sadic



