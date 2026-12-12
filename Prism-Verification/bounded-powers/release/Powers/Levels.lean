import Nonunit.Base

/-! Actual levels, elapsed powers, and the symbolic language.
The auxiliary one-rule family supplies only matrix data. -/

open Matrix Filter Finset Set Topology CommonMatrix Price Price.Directive
namespace Powers

variable {A I : Type*} [Fintype A] [DecidableEq A]

structure Bank (A I : Type*) [Fintype A] [DecidableEq A] where
  core : Family A Unit
  rule : I → Rule A
  q : I → ℕ
  Q : ℕ
  pos : ∀ i, 0 < q i
  cap : ∀ i, q i ≤ Q
  eqn : ∀ i, incidence (rule i) = core.matrix ^ q i

namespace Bank
variable (F : Bank A I)

abbrev matrix := F.core.matrix
def directive (w : ℕ → I) : Price.Directive.Seq A := fun k => F.rule (w k)

def E (w : ℕ → I) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => E w s m + F.q (w (s+m))

theorem add (w : ℕ → I) (s m k : ℕ) :
    F.E w s (m+k) = F.E w s m + F.E w (s+m) k := by
  induction k with
  | zero => simp [E]
  | succ k ih =>
    change F.E w s (m+k) + F.q (w (s+(m+k))) =
      F.E w s m + (F.E w (s+m) k + F.q (w (s+m+k)))
    rw [ih, Nat.add_assoc s m k, Nat.add_assoc]

theorem mono (w : ℕ → I) (s : ℕ) : StrictMono (F.E w s) :=
  strictMono_nat_of_lt_succ fun m => by rw [E]; exact Nat.lt_add_of_pos_right (F.pos _)

theorem lower (w : ℕ → I) (s m : ℕ) : m ≤ F.E w s m := (F.mono w s).id_le m

theorem upper (w : ℕ → I) (s m : ℕ) : F.E w s m ≤ m * F.Q := by
  induction m with
  | zero => simp [E]
  | succ m ih => rw [E,Nat.succ_mul]; exact Nat.add_le_add ih (F.cap _)

theorem mat_eq_pow (w : ℕ → I) (s m : ℕ) :
    mat (F.directive w) s m = F.matrix ^ F.E w s m := by
  induction m with
  | zero => simp [E]
  | succ m ih =>
    rw [mat_append, ih, E, pow_add]
    congr 1
    change incidence (block (F.directive w) (s+m) 1) = _
    have he : block (F.directive w) (s+m) 1 = F.rule (w (s+m)) := by
      funext i
      simp [block, directive]
    rw [he]; exact F.eqn _

theorem length_bound :
    ∃ K : ℕ, ∀ i a, (F.rule i a).length ≤ K := by
  obtain ⟨K,hK⟩ := Finite.exists_le fun x : Fin (F.Q+1) × A =>
    (∑ j, (F.matrix ^ x.1.val) j x.2).toNat
  refine ⟨K, fun i a => ?_⟩
  have h := hK (⟨F.q i, Nat.lt_succ_of_le (F.cap i)⟩,a)
  change (∑ j, (F.core.matrix ^ F.q i) j a).toNat ≤ K at h
  rw [← F.eqn] at h
  change (∑ j, counts (F.rule i a) j).toNat ≤ K at h
  simpa only [sum_counts, Int.toNat_natCast] using h

theorem cross (w : ℕ → I) (s m : ℕ) :
    ∃ l, m < F.E w s l ∧ F.E w s l ≤ m + F.Q := by
  have h : ∃ l, m < F.E w s l := ⟨m+1, F.lower w s _⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  have hpos : Nat.find h ≠ 0 := by
    intro hz
    have hs := Nat.find_spec h
    simp [hz,E] at hs
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hu := Nat.find_min h (show l < Nat.find h by omega)
  rw [hl,E]
  exact Nat.add_le_add (le_of_not_gt hu) (F.cap _)
end Bank

variable {F : Bank A I}

structure Good (F : Bank A I) : Prop where
  letters : 2 ≤ Fintype.card A
  primitive : Primitive F.matrix
  nonsingular : F.matrix.det ≠ 0
  pisot : IrreduciblePisot F.matrix

theorem Good.base (h : Good F) : Nonunit.DataOK F.core :=
  ⟨h.letters,h.primitive,h.nonsingular,h.pisot⟩

theorem Good.alphabet (h : Good F) : Nonempty A := h.base.alphabet

theorem Good.eventually_positive (h : Good F) (w : ℕ → I) (s : ℕ) :
    ∀ᶠ p in atTop, ∀ i j, 0 < mat (F.directive w) s p i j := by
  have hp := h.base.eventually_positive (fun _ => ()) 0
  simp only [Family.mat_eq_pow] at hp
  simp only [F.mat_eq_pow]
  exact (F.mono w s).tendsto_atTop.eventually hp

theorem Good.nonempty_block (h : Good F) (w : ℕ → I) (s m : ℕ) (j : A) :
    0 < (block (F.directive w) s m j).length := by
  obtain ⟨i, hi⟩ := h.base.column (fun _ => ()) 0 (F.E w s m) j
  rw [Family.mat_eq_pow, ← show mat (F.directive w) s m = F.core.matrix ^ F.E w s m from
    F.mat_eq_pow w s m, mat_entry] at hi
  by_contra! he
  simp [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero he)] at hi

open List

theorem Good.occurs (h : Good F) (w : ℕ → I) (s : ℕ) {u : List A} (hw : u ∈ language (F.directive w) s) :
    ∀ᶠ p in atTop, ∀ j, u <:+: block (F.directive w) s p j := by
  obtain ⟨m, i, hi⟩ := hw
  obtain ⟨r, hr⟩ := eventually_atTop.mp (h.eventually_positive w (s+m))
  refine eventually_atTop.mpr ⟨m+r, fun k hk j => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
  have hpos := hr t (by omega) i j
  rw [mat_entry] at hpos
  have hm : [i] <:+: block (F.directive w) (s+m) t j :=
    (singleton_infix_iff _ _).2 (count_pos_iff.mp (by exact_mod_cast hpos))
  rw [block_append]
  exact hi.trans (by simpa only [flatMap_singleton] using hm.flatMap (block (F.directive w) s m))

theorem Good.growth (h : Good F) (w : ℕ → I) (s : ℕ) (D : ℕ) :
    ∀ᶠ p in atTop, ∀ j, D ≤ (block (F.directive w) s p j).length := by
  induction D with
  | zero => exact Eventually.of_forall fun _ _ => Nat.zero_le _
  | succ D ih =>
    by_cases hD : D = 0
    · subst D; exact Eventually.of_forall fun _ _ => h.nonempty_block w _ _ _
    obtain ⟨m, hm⟩ := ih.exists
    obtain ⟨r, hr⟩ := eventually_atTop.mp (h.eventually_positive w (s+m))
    refine eventually_atTop.mpr ⟨m+r, fun k hk j => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ k by omega)
    have hlen : (Fintype.card A : ℤ) ≤ ((block (F.directive w) (s+m) t j).length : ℤ) := by
      rw [← sum_counts]
      calc
        _ = ∑ _ : A, (1 : ℤ) := by simp
        _ ≤ _ := sum_le_sum fun i _ => Int.add_one_le_of_lt (hr t (by omega) i j)
    have htwo : 2 ≤ (block (F.directive w) (s+m) t j).length :=
      h.letters.trans (by exact_mod_cast hlen)
    rw [block_append]
    exact le_trans (by omega : D + 1 ≤ 2 * D)
      ((Nat.mul_le_mul_right D htwo).trans (length_lower _ _ _ hm))

theorem Good.decompose (h : Good F) (w : ℕ → I) (s m : ℕ) :
    ∃ K : ℕ, ∀ t ∈ language (F.directive w) s, ∃ p u q : List A, u ∈ language (F.directive w) (s+m) ∧
      p.length ≤ K ∧ q.length ≤ K ∧ t = p ++ u.flatMap (block (F.directive w) s m) ++ q := by
  let _ : Nonempty A := h.alphabet
  obtain ⟨K, hK⟩ := Finite.exists_le fun a => (block (F.directive w) s m a).length
  refine ⟨K, fun t ht => ?_⟩
  obtain ⟨k, hk, hkm⟩ := ((h.occurs w s ht).and (eventually_ge_atTop m)).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkm
  obtain ⟨a⟩ := h.alphabet
  have hi := hk a
  rw [block_append] at hi
  obtain ⟨p, u, q, hu, hp, hq, he⟩ := split_factor _ hK hi
  exact ⟨p, u, q, ⟨j, a, hu⟩, hp, hq, he⟩

theorem Good.uniform_recurrence (h : Good F) (w : ℕ → I) (s : ℕ)
    {u₀ : List A} (hw : u₀ ∈ language (F.directive w) s) :
    ∃ K, ∀ v ∈ language (F.directive w) s, K ≤ v.length → u₀ <:+: v := by
  obtain ⟨m, hm⟩ := (h.occurs w s hw).exists
  obtain ⟨K, hK⟩ := h.decompose w s m
  refine ⟨2*K+1, fun v hv hlen => ?_⟩
  obtain ⟨p, u, q, _, hp, hq, rfl⟩ := hK v hv
  cases u with
  | nil => simp at hlen; omega
  | cons a u =>
    rw [flatMap_cons]
    exact (hm a).trans (by rw [← append_assoc, append_assoc (p ++ _)]; exact infix_append _ _ _)


variable [TopologicalSpace A] [DiscreteTopology A]

theorem Good.nonempty (h : Good F) (w : ℕ → I) (s : ℕ) :
    (space (F.directive w) s).Nonempty := by
  obtain ⟨a⟩ := h.alphabet
  have hex (r : ℕ) : ∃ j, 2*r ≤ (block (F.directive w) s j a).length :=
    (h.growth w s (2*r)).exists.imp fun _ h' => h' a
  choose j hj using hex
  let xs (r : ℕ) (i : ℤ) := (block (F.directive w) s (j r) a).getD (i + r).toNat a
  obtain ⟨x, φ, hφ, hx⟩ := CompactSpace.tendsto_subseq xs
  refine ⟨x, fun z m => ?_⟩
  have he : ∀ᶠ r in atTop, ∀ i : Fin m, xs (φ r) (z+i.val) = x (z+i.val) := by
    apply eventually_all.mpr
    intro i
    exact (tendsto_pi_nhds.mp hx (z+i.val)).eventually
      (show ∀ᶠ y in 𝓝 (x (z+i.val)), y = x (z+i.val) from
        (isOpen_discrete {x (z+i.val)}).mem_nhds (mem_singleton _))
  obtain ⟨r, hr, hlarge⟩ :=
    (he.and (hφ.tendsto_atTop.eventually (eventually_ge_atTop (z.natAbs + m)))).exists
  have heq : window (xs (φ r)) z m = window x z m := congrArg List.ofFn (funext hr)
  rw [← heq]
  have hlen := hj (φ r)
  exact ⟨j (φ r), a, window_infix _ a (φ r) z m (by omega) (by omega)⟩

omit [DiscreteTopology A] in
theorem Good.minimal (h : Good F) (w : ℕ → I) (s : ℕ) (x : space (F.directive w) s) :
    DenseRange (fun t : ℕ => ((shift (F.directive w) s)^[t]) x) := by
  intro y
  have hev (r : ℕ) : ∃ t : ℕ, ∀ i : ℤ, i.natAbs ≤ r → x.val (i+t) = y.val i := by
    obtain ⟨K, hK⟩ := h.uniform_recurrence w s (y.property (-(r : ℤ)) (2*r+1))
    exact centered_window (m := K) (hK _ (x.property 0 K) (by simp))
  choose f hf using hev
  have ht : Tendsto (fun r => ((shift (F.directive w) s)^[f r]) x) atTop (𝓝 y) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop i.natAbs] with r hr
    rw [shift_iterate]
    exact hf r i hr
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun r => ⟨f r, rfl⟩)

end Powers
