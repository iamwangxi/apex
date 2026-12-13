import Topo.SurfaceCurveHomeomorphism
import Topo.CurveComplexClassical

/-! The model theorem transported using exactly the original classical inputs. -/
noncomputable section
namespace Topo.GenusTwo.HomeomorphismTransport
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical
universe u
variable {X : Type u} [TopologicalSpace X]

def modelRealizationHomeomorph (h : X ≃ₜ Space) :
    (SurfaceCurves.C1 X).Realization ≃ₜ K.Realization :=
  SurfaceCurves.HomeomorphismTransport.realizationHomeomorph h

/-- No new classical input is required for homeomorphism transport. -/
theorem contractible (h : X ≃ₜ Space)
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
    ContractibleSpace (SurfaceCurves.C1 X).Realization := by
  let : ContractibleSpace K.Realization := CurveComplexClassical.genus_two_contractible
    c1 c1r c3 c2a c2b c4i c4ls c4m hS hB c5e c5g c5c properArc alexander hm hHcone hHL hMC hCC hBH hDCC hOCC hE hTC hSquare hPower curveG curveP curveC curveA curveT curveI curveB curveE diskJ boundary interiorG interiorB annulusC disjointA interiorE parallel closedBaer closedSlopes
  exact (modelRealizationHomeomorph h).contractibleSpace

end Topo.GenusTwo.HomeomorphismTransport
