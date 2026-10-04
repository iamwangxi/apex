import Topo.CurveComplexTextbookAssembly
import Topo.SurgerySpecifications
import Topo.LoopCrossingPush
import Topo.NonloopCrossingPush

/-! CurveComplexClassical: replace the Hatcher contractibility parameter of the CurveComplexTextbook theorem by
the proved reduction of `SurgerySpecifications`, with the loop and non-loop crossing
pushes (specifications B and C) proved from the PLBigonSurgery disk inputs. The non-loop
disk-side specification A is still an explicit argument here; the final
theorem supplies it. -/

noncomputable section

namespace Topo.CurveComplexClassical
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

/-- Contractibility of the sphere arc complex `A` from classical inputs and
specification A. Specifications B and C are proved; C5s is derived from PLBigonSurgery. -/
theorem hatcher_contractible_of_disk_side
    (c1 : RelativeTameness) (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (hm : JointMinimalPosition.FiniteSimultaneousMinimalPosition)
    (hSide : SurgerySpecifications.NonloopDiskSide) :
    ContractibleSpace A.Realization :=
  SurgerySpecifications.contractible_of_specs c1 c5g c4i c4ls hm c2b c2a c5c
    (PLBigonSurgery.bigonSurgeryWithSpectators_of_classical ⟨c2a, properArc, alexander⟩)
    hSide (SurgerySpecifications.loopcrossingpush_proved c2a properArc alexander)
    (SurgerySpecifications.nonloopcrossingpush_proved c2a properArc alexander)

/-- The CurveComplexTextbook theorem with `hHatcher` removed: Hatcher contractibility is
derived from the classical inputs, `hm`, and specification A (last argument).
The first 45 parameters are in the order of the final theorem. -/
theorem genus_two_contractible_of_disk_side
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
    (closedBaer : CappedTorusBridge.ClosedTorusCurveBaer) (closedSlopes : CappedTorusBridge.ClosedTorusSlopes)
    (hSide : SurgerySpecifications.NonloopDiskSide) :
    ContractibleSpace GenusTwo.K.Realization :=
  CurveComplexTextbook.genus_two_contractible_of_closed_torus_and_surgery c1 c1r c3 c2a c2b c4i c4ls c4m
    hS hB c5e c5g c5c properArc alexander hHcone hHL hMC hCC hBH hDCC hOCC hE hTC
    hSquare hPower
    (hatcher_contractible_of_disk_side c1 c2a c2b c4i c4ls c5g c5c properArc alexander
      hm hSide)
    curveG curveP curveC curveA curveT curveI curveB curveE diskJ boundary interiorG
    interiorB annulusC disjointA interiorE parallel closedBaer closedSlopes

end Topo.CurveComplexClassical
