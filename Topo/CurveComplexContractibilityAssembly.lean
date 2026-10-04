import Topo.LegalArcRetraction
import Topo.ArcCurveSimplicialEquivalence

/-! Final genus-two contractibility from classical inputs and the current A
contractibility premise. The completed RealRibbonLegality removes the last filling parameter. -/
noncomputable section
open Set Topology
namespace Topo.CurveComplexContractibility
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

theorem conditional_contractibility_chain_direct
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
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
  let : ContractibleSpace X.Realization := X_contractible_of_A
    c1 c1r c3 c1e c2a c2b c4i c4ls c4m c4d c5e c5g c5c c5s hHatcher
  let P := ClassicalCurveContractibility.proposition61_of_classical
    hHcone c1 hHL c2a c2b hBH hE hTC hHR hCC hMC hDCC hOCC
  let : ContractibleSpace GenusTwo.KPrime.Realization :=
    P.realizationHomeomorph.symm.contractibleSpace
  let : ContractibleSpace (GenusTwo.K.deletion GenusTwo.Sep).Realization := by
    change ContractibleSpace GenusTwo.KPrime.Realization
    infer_instance
  have hk : ContractibleSpace GenusTwo.K.Realization :=
    (GenusTwoInputs.theorem68_from_classical
      curveG curveP curveC curveA curveT curveI curveL curveN curveS).contractible
  exact ⟨inferInstance, inferInstance, hk⟩

/-- Conditional contractibility of the fixed genus-two C₁. No parameter
directly supplies Proposition 6.1, a dictionary bijection, adjacency equivalence,
Budget, Cone, a uniform bound, or contractibility of K. C4d and HR are inputs
to this direct interface: they carry the local core of Lemma 10.4 and the arc
recovery of Lemma 4.10(ii). In the strengthened main theorem these two inputs
are derived from the listed standard disk and twist theorems. L and N are
also direct inputs here and are derived in that main theorem. -/
theorem genus_two_contractible_direct
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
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
    ContractibleSpace GenusTwo.K.Realization :=
  (conditional_contractibility_chain_direct
    c1 c1r c3 c1e c2a c2b c4i c4ls c4m c4d c5e c5g c5c c5s
    hHcone hHL hMC hCC hBH hDCC hOCC hE hTC hHR hHatcher
    curveG curveP curveC curveA curveT curveI curveL curveN curveS).2.2

end Topo.CurveComplexContractibility
