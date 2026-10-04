import Topo.GenusTwoCoverInputs
import Mathlib.Topology.Homotopy.Lifting

/-! The ordinary homotopy lifting property for the unbranched part of the
project's double cover, including uniqueness over any parameter space. -/

noncomputable section
open Set Topology

namespace Topo.UnbranchedCoverHomotopyLifting
open GenusTwoCoverInputs

/-- The explicit two-sheet charts give a covering away from the marked points. -/
theorem coveringOn_markComplement (C : Cover) :
    IsCoveringMapOn C.p MarkedSphere.marksᶜ := by
  intro x hx
  obtain ⟨A⟩ := C.unbranched x hx
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage
    (show IsEvenlyCovered C.p x Bool from
      ⟨inferInstance, A.region, A.contains, A.open_region,
        A.open_region.preimage C.p.continuous, A.chart, A.projection_eq⟩)

/-- Restricting the projection removes exactly the ramification fibers. -/
theorem unbranchedProjection_isCoveringMap (C : Cover) :
    IsCoveringMap C.unbranchedProjection := by
  exact (coveringOn_markComplement C).isCoveringMap_restrictPreimage

/-- Existence and uniqueness of homotopy lifts, with the initial lift
specified on the whole parameter space, require no further classical input. -/
theorem unbranchedHomotopyLifting : UnbranchedHomotopyLifting := by
  intro C Y _ H f h0
  let cov := unbranchedProjection_isCoveringMap C
  let initial := fun y ↦ (h0 y).symm
  refine ⟨cov.liftHomotopy H f initial, ⟨?_, ?_⟩, ?_⟩
  · exact cov.liftHomotopy_zero H f initial
  · intro t y
    exact congrFun (cov.liftHomotopy_lifts H f initial) (t, y)
  · intro F hF
    apply (cov.eq_liftHomotopy_iff' initial F).mpr
    exact ⟨funext fun p ↦ hF.2 p.1 p.2, hF.1⟩

end Topo.UnbranchedCoverHomotopyLifting
