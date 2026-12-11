import Price.Nested

open Filter Topology

namespace Price.Directive

variable {A : Type*} [Fintype A] [DecidableEq A] {σ : Seq A}

private def edgesFrom (s : A → ℤ) : List A → Finset ((A → ℤ) × A)
  | [] => ∅
  | a :: w => insert (s, a) (edgesFrom (s + counts [a]) w)

/-- Each edge records the starting lattice point and the letter traversed. -/
def edges (w : List A) : Finset ((A → ℤ) × A) := edgesFrom 0 w

omit [Fintype A] in
private theorem counts_empty_word : counts ([] : List A) = 0 := by
  funext i
  simp [counts]

omit [Fintype A] in
private theorem counts_head (a : A) (p : List A) :
    counts (a :: p) = counts [a] + counts p := counts_append [a] p

private theorem mem_edgesFrom (w : List A) (s z : A → ℤ) (a : A) :
    (z,a) ∈ edgesFrom s w ↔ ∃ p t : List A, w = p ++ a :: t ∧ s + counts p = z := by
  induction w generalizing s with
  | nil => simp [edgesFrom]
  | cons c w ih =>
    rw [edgesFrom, Finset.mem_insert, ih]
    constructor
    · rintro (he | ⟨p,t,rfl,hz⟩)
      · cases he
        exact ⟨[], w, rfl, by simp [counts_empty_word]⟩
      · exact ⟨c :: p, t, rfl, by rw [counts_head, ← add_assoc]; exact hz⟩
    · rintro ⟨p,t,he,hz⟩
      cases p with
      | nil =>
        cases he
        left
        simpa [counts_empty_word] using congrArg (fun x => (x, a)) hz.symm
      | cons k p =>
        cases he
        exact Or.inr ⟨p,t,rfl,by simpa only [counts_head c p, add_assoc] using hz⟩

theorem mem_edges (w : List A) (z : A → ℤ) (a : A) :
    (z,a) ∈ edges w ↔ ∃ p t : List A, w = p ++ a :: t ∧ counts p = z := by
  simpa [edges] using mem_edgesFrom w 0 z a

theorem edge_at {A : Type*} [Fintype A] [DecidableEq A] (w : List A) (d : ℕ) (hd : d < w.length) :
    ∃ (p : List A) (a : A) (t : List A), w = p ++ a :: t ∧ p.length = d := by
  induction w generalizing d with
  | nil => simp at hd
  | cons c w ih =>
    cases d with
    | zero => exact ⟨[],c,w,rfl,rfl⟩
    | succ d =>
      obtain ⟨p,a,t,rfl,hp⟩ := ih d (by simpa using hd)
      exact ⟨c :: p,a,t,rfl,by simp [hp]⟩

def loss (u v : List A) : ℕ := (edges u \ edges v).card

theorem loss_triangle (u v w : List A) : loss u w ≤ loss u v + loss v w := by
  unfold loss
  apply le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro e he
  simp only [Finset.mem_sdiff, Finset.mem_union] at *
  by_cases h : e ∈ edges v <;> tauto

private def edgeShift (s : A → ℤ) : ((A → ℤ) × A) ↪ ((A → ℤ) × A) where
  toFun e := (s + e.1, e.2)
  inj' := by rintro ⟨x,a⟩ ⟨y,b⟩ h; simpa using h

private theorem edgesFrom_edgeShift (w : List A) (s h : A → ℤ) :
    edgesFrom (h + s) w = (edgesFrom s w).map (edgeShift h) := by
  induction w generalizing s with
  | nil => simp [edgesFrom]
  | cons c w ih =>
    simp only [edgesFrom, Finset.map_insert, add_assoc, ih (s + counts [c])]
    rfl

private theorem edgesFrom_append (u v : List A) (s : A → ℤ) :
    edgesFrom s (u ++ v) = edgesFrom s u ∪ edgesFrom (s + counts u) v := by
  induction u generalizing s with
  | nil => simp [edgesFrom, counts_empty_word]
  | cons c u ih =>
    simp only [List.cons_append, edgesFrom, ih, Finset.insert_union, counts_head c u, add_assoc]

private theorem edges_append (u v : List A) :
    edges (u ++ v) = edges u ∪ (edges v).map (edgeShift (counts u)) := by
  simp only [edges, edgesFrom_append, zero_add]
  rw [← edgesFrom_edgeShift, add_zero]

theorem loss_prepend (w u v : List A) : loss (w ++ u) (w ++ v) ≤ loss u v := by
  simp only [loss, edges_append]
  rw [← Finset.card_map (s := edges u \ edges v) (edgeShift (counts w)), Finset.map_sdiff]
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_sdiff, Finset.mem_union] at *
  tauto

theorem loss_append (u v w : List A) (h : counts u = counts v) :
    loss (u ++ w) (v ++ w) ≤ loss u v := by
  simp only [loss, edges_append, h]
  apply Finset.card_le_card
  intro e he
  simp only [Finset.mem_sdiff, Finset.mem_union] at *
  tauto

def SlowPair (σ : Seq A) (b : ℕ → ℕ) (u v : List A) : Prop :=
  Tendsto (fun r => (loss (u.flatMap (block σ 0 (b r))) (v.flatMap (block σ 0 (b r))) : ℝ) /
    total (mat σ 0 (b r))) atTop (𝓝 0)

private theorem total_mat_nonneg (m : ℕ) : 0 ≤ total (mat σ 0 m) := by
  apply Finset.sum_nonneg
  intro i _
  rw [sizes_mat]
  positivity

private theorem slow_of_loss_le {b : ℕ → ℕ} {u v x y : List A} (h : SlowPair σ b x y)
    (hle : ∀ φ : Rule A, loss (u.flatMap φ) (v.flatMap φ) ≤ loss (x.flatMap φ) (y.flatMap φ)) :
    SlowPair σ b u v := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun r => div_nonneg (Nat.cast_nonneg _) (total_mat_nonneg _)
  · exact fun r => div_le_div_of_nonneg_right (Nat.cast_le.mpr (hle _)) (total_mat_nonneg _)

private theorem slow_trans {b : ℕ → ℕ} {u v w : List A}
    (h₁ : SlowPair σ b u v) (h₂ : SlowPair σ b v w) : SlowPair σ b u w := by
  unfold SlowPair at *
  have h := h₁.add h₂
  rw [zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · exact fun r => div_nonneg (Nat.cast_nonneg _) (total_mat_nonneg _)
  · intro r
    simp only [← add_div, ← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (loss_triangle _ _ _)) (total_mat_nonneg _)

theorem slow_perm {b : ℕ → ℕ} (hs : ∀ a c : A, SlowPair σ b [a,c] [c,a])
    {u v : List A} (hp : u.Perm v) : SlowPair σ b u v := by
  induction hp with
  | nil => simp [SlowPair, loss]
  | cons a hp ih =>
    apply slow_of_loss_le ih
    intro φ
    simp only [List.flatMap_cons]
    exact loss_prepend _ _ _
  | swap a c w =>
    apply slow_of_loss_le (hs c a)
    intro φ
    change loss (([c,a] ++ w).flatMap φ) (([a,c] ++ w).flatMap φ) ≤ _
    simp only [List.flatMap_append]
    apply loss_append
    simp [counts_append, add_comm]
  | trans _ _ ih₁ ih₂ => exact slow_trans ih₁ ih₂

end Price.Directive
