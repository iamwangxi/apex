import Topo.CurveComplexClassical
import Topo.UnbranchedCoverHomotopyLifting
import Topo.AnnulusIsotopyFromBaer
import Topo.DiskSchoenfliesFromSphere
import Topo.CappedBoundaryPreservation
import Topo.DiskAlexanderScaling
import Topo.GenusTwoHomeomorphismContractibility

/-! The main theorem with five former inputs discharged: homotopy lifting
and Alexander's disk trick are proved outright; annulus isotopy follows from
closed-curve Baer, and disk Schoenflies and boundary preservation follow from
Jordan--Schoenflies. The remaining 40 parameters keep their previous order. -/

noncomputable section

namespace Topo.CurveComplexMain
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

/-- The strong deformation retraction of the sphere arc complex `A` onto `X`;
Alexander's disk trick is proved, so fourteen classical inputs remain. -/
def strongDeformationRetraction_X
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy)
    (hS : TwoPointDiskTwist.DiskArcStraightening) (hB : TwoPointDiskTwist.TwoStrandBraidGeneration)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies) :
    Complex.StrongDeformationRetract
      (ConditionalCurveContractibility.X_subset_A c1 c5g c5c
        (PLBigonSurgery.bigonSurgeryWithSpectators_of_classical
          ⟨c2a, properArc, DiskAlexanderScaling.diskAlexander⟩)) :=
  CurveComplexTextbook.real_strongDeformationRetraction_X_standard_of_surgery c1 c1r c3 c2a c2b c4i c4ls
    c4m hS hB c5e c5g c5c properArc DiskAlexanderScaling.diskAlexander

/-- Contractibility of the sphere arc complex `A`; Alexander's disk trick is
proved, so nine classical inputs remain. -/
theorem hatcher_contractible
    (c1 : RelativeTameness) (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c5g : GraphGeneralPosition) (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies)
    (hm : JointMinimalPosition.FiniteSimultaneousMinimalPosition) :
    ContractibleSpace A.Realization :=
  CurveComplexClassical.hatcher_contractible c1 c2a c2b c4i c4ls c5g c5c properArc
    DiskAlexanderScaling.diskAlexander hm

/-- The genus-two curve complex is contractible. All 40 parameters are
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
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies)
    (hm : JointMinimalPosition.FiniteSimultaneousMinimalPosition)
    (hHcone : ConeCompatibleCoverExists)
    (hMC : SymmetricMappingClasses) (hCC : ChangeCoordinates) (hBH : BirmanHilden)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (hE : EquivariantCollar) (hTC : TwistComparison)
    (hSquare : TwoPointDiskTwist.HalfTwistSquareNormalForm) (hPower : TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity)
    (curveG : GenusTwoInputs.GeneralPosition) (curveP : GenusTwoInputs.SeparatingParity)
    (curveC : GenusTwoInputs.SeparatingCut)
    (curveT : GenusTwoInputs.TorusDichotomy) (curveI : GenusTwoInputs.IncompressibleEssential)
    (curveB : GenusTwoInputs.BigonCriterion) (curveE : GenusTwoInputs.ClosedCurveBaer)
    (interiorG : StandardSubsurfaceCurves.InteriorGeneralPosition) (interiorB : StandardSubsurfaceCurves.InteriorBigonCriterion)
    (annulusC : StandardSubsurfaceCurves.AnnulusCircleClassification) (disjointA : StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
    (interiorE : StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : StandardSubsurfaceCurves.ParallelCopy)
    (closedBaer : CappedTorusBridge.ClosedTorusCurveBaer) (closedSlopes : CappedTorusBridge.ClosedTorusSlopes) :
    ContractibleSpace GenusTwo.K.Realization :=
  CurveComplexClassical.genus_two_contractible c1 c1r c3 c2a c2b c4i c4ls c4m hS hB c5e c5g c5c
    properArc DiskAlexanderScaling.diskAlexander hm hHcone
    UnbranchedCoverHomotopyLifting.unbranchedHomotopyLifting
    hMC hCC hBH hDCC hOCC hE hTC hSquare hPower
    curveG curveP curveC (AnnulusIsotopyFromBaer.annulusIsotopy_of_closedCurveBaer curveE)
    curveT curveI curveB curveE
    (DiskSchoenfliesFromSphere.diskSchoenflies_of_jordan c2a)
    (CappedBoundaryPreservation.boundaryPreservation_of_jordan c2a)
    interiorG interiorB annulusC disjointA interiorE parallel closedBaer closedSlopes

/-- Transport along a homeomorphism: for any space homeomorphic to the
octagon model, the complex of curves pairwise meeting at most once is
contractible, from the same 40 classical inputs. -/
theorem genus_two_contractible_of_homeomorph {X : Type*} [TopologicalSpace X]
    (h : X ≃ₜ GenusTwo.Space)
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy)
    (hS : TwoPointDiskTwist.DiskArcStraightening) (hB : TwoPointDiskTwist.TwoStrandBraidGeneration)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : ClassicalInputs.BigonCriterion)
    (properArc : PLBigonSurgery.ProperDiskArcSchoenflies)
    (hm : JointMinimalPosition.FiniteSimultaneousMinimalPosition)
    (hHcone : ConeCompatibleCoverExists)
    (hMC : SymmetricMappingClasses) (hCC : ChangeCoordinates) (hBH : BirmanHilden)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (hE : EquivariantCollar) (hTC : TwistComparison)
    (hSquare : TwoPointDiskTwist.HalfTwistSquareNormalForm) (hPower : TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity)
    (curveG : GenusTwoInputs.GeneralPosition) (curveP : GenusTwoInputs.SeparatingParity)
    (curveC : GenusTwoInputs.SeparatingCut)
    (curveT : GenusTwoInputs.TorusDichotomy) (curveI : GenusTwoInputs.IncompressibleEssential)
    (curveB : GenusTwoInputs.BigonCriterion) (curveE : GenusTwoInputs.ClosedCurveBaer)
    (interiorG : StandardSubsurfaceCurves.InteriorGeneralPosition) (interiorB : StandardSubsurfaceCurves.InteriorBigonCriterion)
    (annulusC : StandardSubsurfaceCurves.AnnulusCircleClassification) (disjointA : StandardSubsurfaceCurves.DisjointIsotopicAnnulus)
    (interiorE : StandardSubsurfaceCurves.InteriorCurveBaer) (parallel : StandardSubsurfaceCurves.ParallelCopy)
    (closedBaer : CappedTorusBridge.ClosedTorusCurveBaer) (closedSlopes : CappedTorusBridge.ClosedTorusSlopes) :
    ContractibleSpace (SurfaceCurves.C1 X).Realization := by
  haveI : ContractibleSpace GenusTwo.K.Realization :=
    genus_two_contractible c1 c1r c3 c2a c2b c4i c4ls c4m hS hB c5e c5g c5c properArc hm
      hHcone hMC hCC hBH hDCC hOCC hE hTC hSquare hPower curveG curveP curveC curveT
      curveI curveB curveE interiorG interiorB annulusC disjointA interiorE parallel
      closedBaer closedSlopes
  exact (GenusTwo.HomeomorphismTransport.modelRealizationHomeomorph h).contractibleSpace

end Topo.CurveComplexMain
