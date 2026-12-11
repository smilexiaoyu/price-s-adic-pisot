import Nonunit.Koopman
import Nonunit.Density

open Function Filter MeasureTheory Finset
open scoped Topology
noncomputable section
namespace Nonunit

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X] {T : X → X}

/-- Spectral criterion on compact systems, valid also for noninvertible maps. -/
theorem Mean.pure [Nonempty X] (h : Mean T) (ht : Continuous T)
    (hd : ∀ x, DenseRange fun n : ℕ => T^[n] x) : Price.PureSystem T := by
  obtain ⟨μ,hp,_,hμ⟩ := exists_measurePreserving_probabilityMeasure ht
  refine ⟨μ,hμ,⟨inferInstance,hp,?_⟩,fun ν _ hn => h.unique ht hd hn hp⟩
  change (eig (op hp)).topologicalClosure = ⊤
  apply top_unique
  intro z _
  have hr := ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by simp)
  refine closure_minimal ?_ (eig (op hp)).isClosed_topologicalClosure (hr z)
  rintro _ ⟨f,rfl⟩
  exact recover (op hp) _ (h.returns_L2 ht hp f)

end Nonunit
