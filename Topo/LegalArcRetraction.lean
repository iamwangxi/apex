import Topo.LegalArcCone
import Topo.LegalArcUniformBound
import Topo.CurveContractibilityAssembly

/-! Strong deformation retractions A → Y₀ = X using RealRibbonLegality Legal. -/
noncomputable section
open Set Topology
namespace Topo.CurveComplexContractibility
open MarkedSphere ClassicalInputs RealRibbon
attribute [local instance] Classical.propDecidable

/-- StratifiedContraction on the real filtration, with the uniform bound proved above. -/
def real_strongDeformationRetraction_Y0
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators) :
    Complex.StrongDeformationRetract (badFiltration.stage_subset 0) :=
  badFiltration.strongDeformationRetraction 1920
    (real_coneHypothesis c1 c1r c3 c1e c2a c2b c4i c4ls c4m c4d c5e c5g c5c c5s)
    (bad_card_le_1920 c1 c1r c3 c1e c2a c4i c4ls)

theorem real_nonempty_strongDeformationRetraction_Y0
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators) :
    Nonempty (Complex.StrongDeformationRetract (badFiltration.stage_subset 0)) :=
  ⟨real_strongDeformationRetraction_Y0
    c1 c1r c3 c1e c2a c2b c4i c4ls c4m c4d c5e c5g c5c c5s⟩

/-- Transport the TARGET complex along equality, retaining the natural
inclusion and its strong relative fixed-point condition. -/
def real_strongDeformationRetraction_X
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators) :
    Complex.StrongDeformationRetract (ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s) := by
  have hz := stage_zero_eq_X c1 c5g c5c c5s
  let D := real_strongDeformationRetraction_Y0
    c1 c1r c3 c1e c2a c2b c4i c4ls c4m c4d c5e c5g c5c c5s
  exact ConditionalCurveContractibility.targetCongr D hz (ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s)

theorem real_nonempty_strongDeformationRetraction_X
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators) :
    Nonempty (Complex.StrongDeformationRetract (ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s)) :=
  ⟨real_strongDeformationRetraction_X
    c1 c1r c3 c1e c2a c2b c4i c4ls c4m c4d c5e c5g c5c c5s⟩

/-- Hatcher here is explicitly about THIS A and THIS realization. -/
theorem X_contractible_of_A
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (hHatcher : ContractibleSpace A.Realization) :
    ContractibleSpace X.Realization := by
  let := hHatcher
  exact (real_strongDeformationRetraction_X
    c1 c1r c3 c1e c2a c2b c4i c4ls c4m c4d c5e c5g c5c c5s).target_contractible

end Topo.CurveComplexContractibility
