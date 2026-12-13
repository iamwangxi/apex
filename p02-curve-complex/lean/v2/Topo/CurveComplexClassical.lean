import Topo.CurveComplexClassicalAssembly
import Topo.ArcSurgeryTaskSideProved

/-! CurveComplexClassical: contractibility of the genus-two curve complex with no Hatcher
premise. Hatcher contractibility of the sphere arc complex `A` is derived from
the classical inputs, the disk inputs and finite simultaneous minimal position;
all three specifications of the Hatcher split are proved. -/

noncomputable section

namespace Topo.CurveComplexClassical
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

/-- Contractibility of the sphere arc complex `A` from classical inputs only. -/
theorem hatcher_contractible
    (c1 : RelativeTameness) (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (hm : JointMinimalPosition.FiniteSimultaneousMinimalPosition) :
    ContractibleSpace A.Realization :=
  hatcher_contractible_of_disk_side c1 c2a c2b c4i c4ls c5g c5c properArc alexander hm
    (SurgerySpecifications.nonloopdiskside_proved c1 c2a c2b properArc alexander)

/-- The genus-two curve complex is contractible. All 45 parameters are
classical inputs; there is no Hatcher contractibility parameter. -/
theorem genus_two_contractible
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy)
    (hS : TwoPointDiskTwist.DiskArcStraightening) (hB : TwoPointDiskTwist.TwoStrandBraidGeneration)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (hm : JointMinimalPosition.FiniteSimultaneousMinimalPosition)
    (hHcone : ConeCompatibleCoverExists) (hHL : UnbranchedHomotopyLifting)
    (hMC : SymmetricMappingClasses) (hCC : ChangeCoordinates) (hBH : BirmanHilden)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (hE : EquivariantCollar) (hTC : TwistComparison)
    (hSquare : TwoPointDiskTwist.HalfTwistSquareNormalForm) (hPower : TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity)
    (curveG : GenusTwoInputs.GeneralPosition) (curveP : GenusTwoInputs.SeparatingParity)
    (curveC : GenusTwoInputs.SeparatingCut) (curveA : GenusTwoInputs.AnnulusIsotopy)
    (curveT : GenusTwoInputs.TorusDichotomy) (curveI : GenusTwoInputs.IncompressibleEssential)
    (curveB : GenusTwoInputs.BigonCriterion) (curveE : GenusTwoInputs.ClosedCurveBaer)
    (diskJ : StandardSubsurfaceCurves.DiskSchoenflies) (boundary : StandardSubsurfaceCurves.BoundaryPreservation)
    (interiorG : StandardSubsurfaceCurves.InteriorGeneralPosition) (interiorB : StandardSubsurfaceCurves.InteriorBigonCriterion)
    (annulusC : StandardSubsurfaceCurves.AnnulusCircleClassification) (disjointA : StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
    (interiorE : StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : StandardSubsurfaceCurves.ParallelCopy)
    (closedBaer : CappedTorusBridge.ClosedTorusCurveBaer) (closedSlopes : CappedTorusBridge.ClosedTorusSlopes) :
    ContractibleSpace GenusTwo.K.Realization :=
  genus_two_contractible_of_disk_side c1 c1r c3 c2a c2b c4i c4ls c4m hS hB c5e c5g c5c
    properArc alexander hm hHcone hHL hMC hCC hBH hDCC hOCC hE hTC hSquare hPower
    curveG curveP curveC curveA curveT curveI curveB curveE diskJ boundary interiorG
    interiorB annulusC disjointA interiorE parallel closedBaer closedSlopes
    (SurgerySpecifications.nonloopdiskside_proved c1 c2a c2b properArc alexander)

end Topo.CurveComplexClassical
