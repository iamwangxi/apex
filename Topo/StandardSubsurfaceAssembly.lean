import Topo.SubsurfaceIsotopyProof
import Topo.ClassicalCurveContractibilityAssembly

/-! The final contractibility theorem with both curve inputs derived internally. -/

noncomputable section
open Set Topology

namespace Topo.StandardSubsurfaceCurves
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

/-- The ClassicalCurveContractibility theorem with L and N derived internally from smaller standard
curve theorems. All other ClassicalCurveContractibility parameters are retained unchanged.
Polygon regularity is obtained from the already supplied cover. -/
theorem genus_two_contractible_of_standard_curves
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : ClassicalInputs.BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (fill : ConditionalCurveContractibility.SameBaseLoopFillings)
    (hHcone : ConeCompatibleCoverExists) (hHL : UnbranchedHomotopyLifting)
    (hMC : SymmetricMappingClasses) (hCC : ChangeCoordinates) (hBH : BirmanHilden)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (hE : EquivariantCollar) (hTC : TwistComparison) (hHR : HalfTwistRigidity)
    (hHatcher : ContractibleSpace A.Realization)
    (curveG : GenusTwoInputs.GeneralPosition) (curveP : GenusTwoInputs.SeparatingParity)
    (curveC : GenusTwoInputs.SeparatingCut) (curveA : GenusTwoInputs.AnnulusIsotopy)
    (curveT : GenusTwoInputs.TorusDichotomy) (curveI : GenusTwoInputs.IncompressibleEssential)
    (curveB : GenusTwoInputs.BigonCriterion) (curveE : GenusTwoInputs.ClosedCurveBaer)
    (diskJ : DiskSchoenflies) (boundary : BoundaryPreservation)
    (interiorG : InteriorGeneralPosition) (interiorB : InteriorBigonCriterion)
    (annulusC : AnnulusCircleClassification) (disjointA : DisjointIsotopicAnnulus)
    (interiorE : InteriorCurveBaer) (parallel : ParallelCopy)
    (curveS : GenusTwoInputs.TorusSlopes) :
    ContractibleSpace GenusTwo.K.Realization := by
  have hM : GenusTwoInputs.PolygonRegularity := by
    obtain ⟨C, _⟩ := hHcone
    exact C.regular
  exact ClassicalCurveContractibility.genus_two_contractible_of_classical
    c1 c1r c3 c1e c2a c2b c4i c4l c4m c4d c5e c5g c5c c5s fill
    hHcone hHL hMC hCC hBH hDCC hOCC hE hTC hHR hHatcher
    curveG curveP curveC curveA curveT curveI
    (incompressibleIsotopy_of_bigon_annulus hM c2a diskJ curveB curveE curveI
      boundary interiorG interiorB annulusC disjointA interiorE parallel)
    (subsurfaceIntersection_of_bigon hM c2a diskJ curveB curveE curveI
      boundary interiorG interiorB) curveS

end Topo.StandardSubsurfaceCurves
