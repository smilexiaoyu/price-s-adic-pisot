import CommonMatrix.Compactness
import Mathlib.Topology.Instances.Nat

/-! # Prefix recurrence on the full directive shift

The concrete prefix-return condition is equivalent to recurrence for the
product topology.  It supplies the strictly increasing witnesses used by
PRICE, with any prescribed fixed positive offset in the return lengths.
-/

open Set Function Filter Topology

namespace CommonMatrix

variable {S : Type*}

def leftShift (w : ℕ → S) : ℕ → S := fun j => w (j + 1)

theorem leftShift_iterate (w : ℕ → S) (n j : ℕ) :
    (leftShift^[n] w) j = w (n + j) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change (leftShift^[n] w) (j + 1) = w (n + 1 + j)
    rw [ih]
    congr 1
    omega

/-- Every finite initial block returns at arbitrarily large positions. -/
def PrefixRecurrent (w : ℕ → S) : Prop :=
  ∀ l N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∀ j < l, w (n + j) = w j

noncomputable def returnTimes {w : ℕ → S} (h : PrefixRecurrent w) (b : ℕ) : ℕ → ℕ
  | 0 => (h b 1).choose
  | k + 1 => (h (k + 1 + b) (returnTimes h b k + 1)).choose

theorem returnTimes_strictMono {w : ℕ → S} (h : PrefixRecurrent w) (b : ℕ) :
    StrictMono (returnTimes h b) := by
  apply strictMono_nat_of_lt_succ
  intro k
  change returnTimes h b k < (h (k + 1 + b) (returnTimes h b k + 1)).choose
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (h _ _).choose_spec.1

theorem returnTimes_match {w : ℕ → S} (h : PrefixRecurrent w) (b k : ℕ) :
    ∀ j < k + b, w (returnTimes h b k + j) = w j := by
  cases k with
  | zero => simpa only [returnTimes, zero_add] using (h b 1).choose_spec.2
  | succ k => exact (h (k + 1 + b) (returnTimes h b k + 1)).choose_spec.2

theorem PrefixRecurrent.exists_strict_returns {w : ℕ → S}
    (h : PrefixRecurrent w) (b : ℕ) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ k j, j < k + b → w (n k + j) = w j :=
  ⟨returnTimes h b, returnTimes_strictMono h b, returnTimes_match h b⟩

variable [TopologicalSpace S]

theorem continuous_leftShift : Continuous (leftShift : (ℕ → S) → ℕ → S) :=
  continuous_pi fun j => continuous_apply (j + 1)

theorem PrefixRecurrent.tendsto_returnTimes {w : ℕ → S}
    (h : PrefixRecurrent w) (b : ℕ) :
    Tendsto (fun k => leftShift^[returnTimes h b k] w) atTop (𝓝 w) := by
  apply tendsto_pi_nhds.mpr
  intro j
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (j + 1)] with k hk
  rw [leftShift_iterate]
  exact (returnTimes_match h b k j (by omega)).symm

theorem PrefixRecurrent.recurrentPoint {w : ℕ → S} (h : PrefixRecurrent w) :
    RecurrentPoint leftShift w := by
  intro U hU hwU N
  have ht := h.tendsto_returnTimes 0
  have he := ht.eventually (hU.mem_nhds hwU)
  obtain ⟨k, hkU, hkN⟩ := (he.and (eventually_ge_atTop N)).exists
  exact ⟨returnTimes h 0 k, hkN.trans ((returnTimes_strictMono h 0).id_le k), hkU⟩

theorem RecurrentPoint.prefixRecurrent [DiscreteTopology S] {w : ℕ → S}
    (h : RecurrentPoint leftShift w) : PrefixRecurrent w := by
  intro l N
  let U : Set (ℕ → S) := {v | ∀ j : Fin l, v j = w j}
  have hU : IsOpen U := by
    have hO (j : Fin l) : IsOpen {v : ℕ → S | v j = w j} := by
      have hc : Continuous (fun v : ℕ → S => v (j : ℕ)) := continuous_apply _
      exact (isOpen_discrete {w j}).preimage hc
    simpa only [U, ofPred_forall] using isOpen_iInter_of_finite hO
  have hwU : w ∈ U := fun _ => rfl
  obtain ⟨n, hn, hnm⟩ := h U hU hwU N
  refine ⟨n, hn, ?_⟩
  intro j hj
  simpa only [leftShift_iterate] using hnm ⟨j, hj⟩

theorem recurrentPoint_iff_prefixRecurrent [DiscreteTopology S] (w : ℕ → S) :
    RecurrentPoint leftShift w ↔ PrefixRecurrent w :=
  ⟨RecurrentPoint.prefixRecurrent, PrefixRecurrent.recurrentPoint⟩

end CommonMatrix
