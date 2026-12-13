import Topo.CappedTorusBridgeAssembly
import Topo.PLBigonSurgerySpectatorSurgery

/-! CurveComplexTextbook: integrate the complete spectator-preserving bigon surgery of PLBigonSurgery into
the CappedTorusBridge closed-torus contractibility theorem and the CurveComplexContractibility sphere retraction.
The existing Jordan--Schoenflies input is shared by both constructions. -/

noncomputable section

namespace Topo.CurveComplexTextbook
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

/-- The CappedTorusBridge contractibility theorem with its C5s input derived from PLBigonSurgery.
Only proper-arc Schoenflies and disk Alexander are added; Jordan--Schoenflies
is the existing `c2a` parameter. All other parameters retain their order. -/
theorem genus_two_contractible_of_closed_torus_and_surgery
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy)
    (hS : TwoPointDiskTwist.DiskArcStraightening) (hB : TwoPointDiskTwist.TwoStrandBraidGeneration)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander)
    (hHcone : ConeCompatibleCoverExists) (hHL : UnbranchedHomotopyLifting)
    (hMC : SymmetricMappingClasses) (hCC : ChangeCoordinates) (hBH : BirmanHilden)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (hE : EquivariantCollar) (hTC : TwistComparison)
    (hSquare : TwoPointDiskTwist.HalfTwistSquareNormalForm) (hPower : TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity)
    (hHatcher : ContractibleSpace A.Realization)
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
  CappedTorusBridge.genus_two_contractible_of_closed_torus c1 c1r c3 c2a c2b c4i c4ls c4m hS hB
    c5e c5g c5c (PLBigonSurgery.bigonSurgeryWithSpectators_of_classical ⟨c2a, properArc, alexander⟩)
    hHcone hHL hMC hCC hBH hDCC hOCC hE hTC hSquare hPower hHatcher
    curveG curveP curveC curveA curveT curveI curveB curveE diskJ boundary interiorG
    interiorB annulusC disjointA interiorE parallel closedBaer closedSlopes

/-- The CurveComplexContractibility strong deformation retraction of the sphere arc complex `A` onto
`X`, with C5s derived from the same two disk inputs and the existing `c2a`.
This construction has no Hatcher contractibility parameter. -/
def real_strongDeformationRetraction_X_standard_of_surgery
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy)
    (hS : TwoPointDiskTwist.DiskArcStraightening) (hB : TwoPointDiskTwist.TwoStrandBraidGeneration)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) (alexander : PLBigonSurgery.DiskAlexander) :
    Complex.StrongDeformationRetract
      (ConditionalCurveContractibility.X_subset_A c1 c5g c5c
        (PLBigonSurgery.bigonSurgeryWithSpectators_of_classical ⟨c2a, properArc, alexander⟩)) :=
  CurveComplexContractibility.real_strongDeformationRetraction_X_standard c1 c1r c3 c2a c2b c4i c4ls c4m hS hB
    c5e c5g c5c (PLBigonSurgery.bigonSurgeryWithSpectators_of_classical ⟨c2a, properArc, alexander⟩)

end Topo.CurveComplexTextbook
