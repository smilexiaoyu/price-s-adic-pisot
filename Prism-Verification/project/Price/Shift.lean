import Price.Growth
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Sequences
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Concrete two-sided S-adic shifts -/

open Filter Topology List Set

namespace Price.Directive

variable {A : Type*} {σ : Seq A} {n l : ℕ → ℕ}

def window (x : ℤ → A) (z : ℤ) (m : ℕ) : List A :=
  List.ofFn (fun i : Fin m => x (z + (i.val : ℤ)))

@[simp] theorem length_window (x : ℤ → A) (z : ℤ) (m : ℕ) :
    (window x z m).length = m := by simp [window]

def space (σ : Seq A) (s : ℕ) : Set (ℤ → A) :=
  {x | ∀ z m, window x z m ∈ language σ s}

def translate {s : ℕ} (a : ℤ) (x : space σ s) : space σ s :=
  ⟨fun i => x.val (i+a), fun z m => by
    have h := x.property (z+a) m
    simpa only [window, add_right_comm z a] using h⟩

@[simp] theorem translate_apply {s : ℕ} (a : ℤ) (x : space σ s) (i : ℤ) :
    (translate a x).val i = x.val (i+a) := rfl

@[simp] theorem translate_zero {s : ℕ} (x : space σ s) : translate 0 x = x := by
  ext i; simp

theorem translate_add {s : ℕ} (a b : ℤ) (x : space σ s) :
    translate (a+b) x = translate a (translate b x) := by ext; simp [add_assoc]

variable [TopologicalSpace A]

theorem continuous_translate (σ : Seq A) (s : ℕ) (a : ℤ) :
    Continuous (translate (σ := σ) (s := s) a) := by
  unfold translate
  apply Continuous.subtype_mk
  exact continuous_pi fun i => (continuous_apply (i+a)).comp
    (continuous_subtype_val : Continuous (fun x : space σ s => x.val))

def shift (σ : Seq A) (s : ℕ) : space σ s ≃ₜ space σ s where
  toFun := translate 1
  invFun := translate (-1)
  left_inv x := by rw [← translate_add, neg_add_cancel, translate_zero]
  right_inv x := by rw [← translate_add, add_neg_cancel, translate_zero]
  continuous_toFun := continuous_translate _ _ _
  continuous_invFun := continuous_translate _ _ _

variable [DiscreteTopology A]

theorem closed_space (σ : Seq A) (s : ℕ) : IsClosed (space σ s) := by
  let f (z : ℤ) (m : ℕ) (x : ℤ → A) := fun i : Fin m => x (z+i.val)
  have hc (z : ℤ) (m : ℕ) : Continuous (f z m) :=
    continuous_pi fun i => continuous_apply _
  have he : space σ s =
      ⋂ z : ℤ, ⋂ m : ℕ, f z m ⁻¹' {w | List.ofFn w ∈ language σ s} := by
    ext x; simp [space, f, window]
  rw [he]
  exact isClosed_iInter fun z => isClosed_iInter fun m =>
    (isClosed_discrete _).preimage (hc z m)

instance [Fintype A] (σ : Seq A) (s : ℕ) : CompactSpace (space σ s) :=
  isCompact_iff_compactSpace.mp (closed_space σ s).isCompact

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem window_infix (w : List A) (a : A) (r : ℕ) (z : ℤ) (m : ℕ)
    (h : -(r : ℤ) ≤ z) (hh : z + m + r ≤ (w.length : ℤ)) :
    window (fun i => w.getD (i + r).toNat a) z m <:+: w := by
  rw [List.infix_iff_getElem?]
  refine ⟨(z + r).toNat, by rw [length_window]; omega, ?_⟩
  intro i hi
  rw [length_window] at hi
  rw [getElem?_eq_getElem (by omega)]
  simp only [window, List.getElem_ofFn, getD_eq_getElem?_getD]
  rw [show (z + (i : ℤ) + r).toNat = i + (z+r).toNat by omega,
    getElem?_eq_getElem (by omega)]
  rfl

theorem PRIC.nonempty [Fintype A] [DecidableEq A] (h : PRIC σ n l) (s : ℕ) :
    (space σ s).Nonempty := by
  obtain ⟨a⟩ := h.alphabet
  have hex (r : ℕ) : ∃ j, 2*r ≤ (block σ s j a).length :=
    (h.growth s (2*r)).exists.imp fun _ h' => h' a
  choose j hj using hex
  let xs (r : ℕ) (i : ℤ) := (block σ s (j r) a).getD (i + r).toNat a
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

end Price.Directive
