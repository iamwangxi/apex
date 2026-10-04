import Topo.ArcCurveSimplicialEquivalence

/-! The ConditionalCurveContractibility contractibility chain with Proposition 6.1 constructed internally.
All remaining classical inputs, the RealRibbonLegality loop-filling obligation, and the
contractibility premise for the exact current A are individually exposed. -/
noncomputable section
open Set Topology

namespace Topo.ClassicalCurveContractibility
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

theorem conditional_contractibility_chain_of_classical
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (fill : ConditionalCurveContractibility.SameBaseLoopFillings)
    (hHcone : ConeCompatibleCoverExists) (hHL : UnbranchedHomotopyLifting)
    (hMC : SymmetricMappingClasses) (hCC : ChangeCoordinates) (hBH : BirmanHilden)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (hE : EquivariantCollar) (hTC : TwistComparison) (hHR : HalfTwistRigidity)
    (hHatcher : ContractibleSpace A.Realization)
    (curveG : GenusTwoInputs.GeneralPosition) (curveP : GenusTwoInputs.SeparatingParity)
    (curveC : GenusTwoInputs.SeparatingCut) (curveA : GenusTwoInputs.AnnulusIsotopy)
    (curveT : GenusTwoInputs.TorusDichotomy) (curveI : GenusTwoInputs.IncompressibleEssential)
    (curveL : GenusTwoInputs.IncompressibleIsotopy)
    (curveN : GenusTwoInputs.SubsurfaceIntersection) (curveS : GenusTwoInputs.TorusSlopes) :
    ContractibleSpace X.Realization ∧ ContractibleSpace GenusTwo.KPrime.Realization ∧
      ContractibleSpace GenusTwo.K.Realization :=
  ConditionalCurveContractibility.conditional_contractibility_chain
    c1 c1r c3 c1e c2a c2b c4i c4l c4m c4d c5e c5g c5c c5s fill
    (proposition61_of_classical hHcone c1 hHL c2a c2b hBH hE hTC hHR hCC hMC hDCC hOCC)
    hHatcher curveG curveP curveC curveA curveT curveI curveL curveN curveS

/-- Conditional contractibility of the fixed genus-two C₁. No parameter
directly supplies Proposition 6.1, a dictionary bijection, adjacency equivalence,
Budget, Cone, a uniform bound, or contractibility of K. C4d and HR are inputs
to this direct interface: they carry the local core of Lemma 10.4 and the arc
recovery of Lemma 4.10(ii). In the strengthened main theorem these two inputs
are derived from the listed standard disk and twist theorems. L and N are
also direct inputs here and are derived in that main theorem. -/
theorem genus_two_contractible_of_classical
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (fill : ConditionalCurveContractibility.SameBaseLoopFillings)
    (hHcone : ConeCompatibleCoverExists) (hHL : UnbranchedHomotopyLifting)
    (hMC : SymmetricMappingClasses) (hCC : ChangeCoordinates) (hBH : BirmanHilden)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (hE : EquivariantCollar) (hTC : TwistComparison) (hHR : HalfTwistRigidity)
    (hHatcher : ContractibleSpace A.Realization)
    (curveG : GenusTwoInputs.GeneralPosition) (curveP : GenusTwoInputs.SeparatingParity)
    (curveC : GenusTwoInputs.SeparatingCut) (curveA : GenusTwoInputs.AnnulusIsotopy)
    (curveT : GenusTwoInputs.TorusDichotomy) (curveI : GenusTwoInputs.IncompressibleEssential)
    (curveL : GenusTwoInputs.IncompressibleIsotopy)
    (curveN : GenusTwoInputs.SubsurfaceIntersection) (curveS : GenusTwoInputs.TorusSlopes) :
    ContractibleSpace GenusTwo.K.Realization :=
  (conditional_contractibility_chain_of_classical
    c1 c1r c3 c1e c2a c2b c4i c4l c4m c4d c5e c5g c5c c5s fill
    hHcone hHL hMC hCC hBH hDCC hOCC hE hTC hHR hHatcher
    curveG curveP curveC curveA curveT curveI curveL curveN curveS).2.2

end Topo.ClassicalCurveContractibility
