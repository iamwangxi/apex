import Topo.CurveComplexContractibilityAssembly
import Topo.OpenEdgeLocalFlatnessProof

/-! OpenEdgeFlatness: substitute the proved C1e into the CurveComplexContractibility assembly. All other inputs
retain their original names, types, and order. -/
noncomputable section
open Set Topology
namespace Topo.OpenEdgeFlatness
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

theorem conditional_contractibility_chain_direct
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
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
      ContractibleSpace GenusTwo.K.Realization := by
  exact Topo.CurveComplexContractibility.conditional_contractibility_chain_direct
    c1 c1r c3 openEdgeLocalFlatness c2a c2b c4i c4ls c4m c4d c5e c5g c5c c5s
    hHcone hHL hMC hCC hBH hDCC hOCC hE hTC hHR hHatcher
    curveG curveP curveC curveA curveT curveI curveL curveN curveS

theorem genus_two_contractible_direct
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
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
    ContractibleSpace GenusTwo.K.Realization := by
  exact Topo.CurveComplexContractibility.genus_two_contractible_direct
    c1 c1r c3 openEdgeLocalFlatness c2a c2b c4i c4ls c4m c4d c5e c5g c5c c5s
    hHcone hHL hMC hCC hBH hDCC hOCC hE hTC hHR hHatcher
    curveG curveP curveC curveA curveT curveI curveL curveN curveS

end Topo.OpenEdgeFlatness
