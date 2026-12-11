import Price.Parents

/-! # Uniform cardinality of horizontal layers and endpoint strips -/
open Matrix Filter Topology Finset
noncomputable section
namespace Price.Directive
variable {A : Type*} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem box_exists (R : ℝ) (m : ℤ) :
    ∃ S : Finset (Edge A), ∀ f : A → ℝ, ‖f‖ ≤ 1 → ∀ e : Edge A,
      ‖piVec f e.1‖ ≤ R → |layerZ e.1| ≤ m → e ∈ S := by
  classical
  obtain ⟨N,hN⟩ := exists_int_ge (R + m)
  let B := Set.univ.pi fun _ : A => Set.Icc (-N) N
  have hb : B.Finite := Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine ⟨hb.toFinset ×ˢ univ,?_⟩
  intro f hf e he hm
  refine mem_product.mpr ⟨hb.mem_toFinset.mpr ?_,mem_univ _⟩
  intro i _
  have hi : |(e.1 i : ℝ)| ≤ (N : ℝ) := by
    have eq : (e.1 i : ℝ) = piVec f e.1 i + (layerZ e.1 : ℝ) * f i := by
      simp [piVec,layerZ]
    rw [eq]
    apply (abs_add_le ..).trans
    apply le_trans _ hN
    refine add_le_add ((norm_le_pi_norm _ i).trans he) ?_
    rw [abs_mul]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) ((norm_le_pi_norm f i).trans hf))
    exact_mod_cast hm
  exact abs_le.mp (by exact_mod_cast hi : |e.1 i| ≤ N)

omit [DecidableEq A] in
theorem piVec_sub (f : A → ℝ) (x y : A → ℤ) : piVec f (x-y) = piVec f x - piVec f y := by
  have ht := piVec_add f (x-y) y
  rw [sub_add_cancel] at ht
  exact eq_sub_iff_add_eq.mpr ht.symm

omit [DecidableEq A] in
theorem piVec_scale (f : A → ℝ) (x : A → ℤ) (t : ℕ) : piVec f (t • x) = (t : ℝ) • piVec f x := by
  induction t with
  | zero => ext i; simp [piVec]
  | succ t ih => rw [succ_nsmul,piVec_add,ih,Nat.cast_add,Nat.cast_one,add_smul,one_smul]

omit [DecidableEq A] in
theorem band_count (f : A → ℝ) (hf : ‖f‖ ≤ 1) (R : ℝ) (W : ℤ) :
    ∃ K : ℕ, ∀ m : ℤ, ∀ S : Finset (Edge A),
      (∀ e ∈ S, ‖piVec f e.1‖ ≤ R ∧ |layerZ e.1 - m| ≤ W) → S.card ≤ K := by
  classical
  obtain ⟨U,hU⟩ := box_exists (A := A) (R+R) (W+W)
  refine ⟨U.card,?_⟩
  intro m S hs
  rcases S.eq_empty_or_nonempty with rfl | ⟨d,hd⟩
  · simp
  apply Finset.card_le_card_of_injOn (fun e => (e.1 - d.1,e.2))
  · intro e he
    refine hU f hf _ ?_ ?_
    · simp only [piVec_sub]
      exact (norm_sub_le ..).trans (add_le_add (hs e he).1 (hs d hd).1)
    · rw [layer_sub,← sub_sub_sub_cancel_right (layerZ e.1) (layerZ d.1) m]
      exact (abs_sub ..).trans (add_le_add (hs e he).2 (hs d hd).2)
  · rintro ⟨x,i⟩ _ ⟨y,j⟩ _ hxy
    simpa using hxy

omit [DecidableEq A] in
theorem collar_count (f : A → ℝ) (hf : ‖f‖ ≤ 1) (R : ℝ) (W : ℤ) :
    ∃ K : ℕ, ∀ m : ℤ, ∀ S : Finset (Edge A),
      (∀ e ∈ S, ‖piVec f e.1‖ ≤ R ∧ |(|layerZ e.1|) - m| ≤ W) → S.card ≤ K := by
  obtain ⟨K,hK⟩ := band_count f hf R W
  refine ⟨K+K,?_⟩
  intro m S hs
  rw [← card_filter_add_card_filter_not (s := S) (p := fun e => 0 ≤ layerZ e.1)]
  apply Nat.add_le_add
  · apply hK m
    intro e he
    obtain ⟨ha,hb⟩ := mem_filter.mp he
    simpa only [abs_of_nonneg hb] using hs e ha
  · apply hK (-m)
    intro e he
    obtain ⟨ha,hb⟩ := mem_filter.mp he
    obtain ⟨hc,hd⟩ := hs e ha
    rw [abs_of_neg (not_le.mp hb)] at hd
    refine ⟨hc,?_⟩
    rw [← abs_neg]
    convert hd using 2
    ring

end Price.Directive
