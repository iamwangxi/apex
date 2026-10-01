import Topo.TwoPointDiskAssembly
import Topo.HalfTwistRigidityProof

/-! Both C4d and HR are replaced, using the same two disk inputs. -/

noncomputable section
open Set Topology
namespace Topo.TwoPointDiskTwist
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

theorem genus_two_contractible_of_standard_disk_twist_inputs
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy)
    (hS : DiskArcStraightening) (hB : TwoStrandBraidGeneration)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (hHcone : ConeCompatibleCoverExists) (hHL : UnbranchedHomotopyLifting)
    (hMC : SymmetricMappingClasses) (hCC : ChangeCoordinates) (hBH : BirmanHilden)
    (hDCC : LiftReverseAdjacency.DisjointPairCoordinates) (hOCC : LiftReverseAdjacency.CrossingPairCoordinates)
    (hE : EquivariantCollar) (hTC : TwistComparison)
    (hSquare : HalfTwistSquareNormalForm) (hPower : NonzeroDehnTwistPowerRigidity)
    (hHatcher : ContractibleSpace A.Realization)
    (curveG : GenusTwoInputs.GeneralPosition) (curveP : GenusTwoInputs.SeparatingParity)
    (curveC : GenusTwoInputs.SeparatingCut) (curveA : GenusTwoInputs.AnnulusIsotopy)
    (curveT : GenusTwoInputs.TorusDichotomy) (curveI : GenusTwoInputs.IncompressibleEssential)
    (curveL : GenusTwoInputs.IncompressibleIsotopy)
    (curveN : GenusTwoInputs.SubsurfaceIntersection) (curveS : GenusTwoInputs.TorusSlopes) :
    ContractibleSpace GenusTwo.K.Realization := by
  exact genus_two_contractible_of_schoenflies_braid
    c1 c1r c3 c1e c2a c2b c4i c4ls c4m hS hB c5e c5g c5c c5s
    hHcone hHL hMC hCC hBH hDCC hOCC hE hTC
    (halfTwistRigidity_of_square_power_schoenflies_braid hS hB hSquare hPower)
    hHatcher curveG curveP curveC curveA curveT curveI curveL curveN curveS

end Topo.TwoPointDiskTwist
