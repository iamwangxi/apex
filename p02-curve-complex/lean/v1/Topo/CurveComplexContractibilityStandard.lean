import Topo.TwoPointDiskTwistAssembly
import Topo.StandardSubsurfaceAssembly
import Topo.OpenEdgeLocalFlatnessProof

/-! Conditional contractibility of the fixed genus-two curve complex.
C4d, HR, L and N are derived from the listed standard disk, twist and surface
inputs; C1e is proved without premises. No parameter directly provides
Proposition 6.1, a dictionary bijection, adjacency equivalence, Budget, Cone,
a uniform bound, or contractibility of K. Spectator-controlled surgery and
torus slopes still carry geometric content, and the exact current-A Hatcher
instance remains a premise. Standard inputs are not unconditional instances. -/

noncomputable section
open Set Topology

namespace Topo.CurveComplexContractibility
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

theorem genus_two_contractible
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy)
    (hS : TwoPointDiskTwist.DiskArcStraightening) (hB : TwoPointDiskTwist.TwoStrandBraidGeneration)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : ClassicalInputs.BigonCriterion) (c5s : BigonSurgeryWithSpectators)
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
    (curveS : GenusTwoInputs.TorusSlopes) :
    ContractibleSpace GenusTwo.K.Realization := by
  have hM : GenusTwoInputs.PolygonRegularity := by
    obtain ⟨C, _⟩ := hHcone
    exact C.regular
  exact TwoPointDiskTwist.genus_two_contractible_of_standard_disk_twist_inputs
    c1 c1r c3 OpenEdgeFlatness.openEdgeLocalFlatness c2a c2b c4i c4ls c4m hS hB c5e c5g c5c c5s
    hHcone hHL hMC hCC hBH hDCC hOCC hE hTC hSquare hPower hHatcher
    curveG curveP curveC curveA curveT curveI
    (StandardSubsurfaceCurves.incompressibleIsotopy_of_bigon_annulus hM c2a diskJ curveB curveE curveI
      boundary interiorG interiorB annulusC disjointA interiorE parallel)
    (StandardSubsurfaceCurves.subsurfaceIntersection_of_bigon hM c2a diskJ curveB curveE curveI
      boundary interiorG interiorB) curveS

/-- The strong deformation retraction of A onto X with C1e proved and C4d
derived from the two standard disk inputs. -/
def real_strongDeformationRetraction_X_standard
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy)
    (hS : TwoPointDiskTwist.DiskArcStraightening) (hB : TwoPointDiskTwist.TwoStrandBraidGeneration)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : ClassicalInputs.BigonCriterion) (c5s : BigonSurgeryWithSpectators) :
    Complex.StrongDeformationRetract (ConditionalCurveContractibility.X_subset_A c1 c5g c5c c5s) :=
  CurveComplexContractibility.real_strongDeformationRetraction_X c1 c1r c3 OpenEdgeFlatness.openEdgeLocalFlatness c2a c2b
    c4i c4ls c4m (TwoPointDiskTwist.diskInteriorEndpointIsotopy_of_schoenflies_braid hS hB)
    c5e c5g c5c c5s

end Topo.CurveComplexContractibility
