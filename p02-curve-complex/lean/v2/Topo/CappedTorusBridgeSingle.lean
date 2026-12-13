import Topo.CappedTorusBridgeAssembly

/-! Optional single-premise variant: put the homotopy invariance of the slope (Farb--Margalit
Proposition 1.5, which is literally a statement about homotopy classes) into the closed-torus
classification.  Then Baer's theorem on the closed torus is a consequence, and the only new
premise is one closed-torus classification statement. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open SurfaceCurves

/-- Closed-torus classification with homotopy invariance of the slope:
freely homotopic essential curves have the same slope. -/
structure ClosedTorusClassificationH extends ClosedTorusClassification where
  homotopy : ∀ c d : Curve CappedTorusModel.StandardTorus, FreeHomotopic c.1 d.1 →
    slope (classOf c) = slope (classOf d)

def ClosedTorusSlopesH : Prop := Nonempty ClosedTorusClassificationH

theorem closedTorusCurveBaer_of_H (cl : ClosedTorusClassificationH) : ClosedTorusCurveBaer := by
  intro c d h
  exact (classOf_eq_iff c d).mp (cl.slope.injective (cl.homotopy c d h))

theorem closedTorusSlopes_of_H (h : ClosedTorusSlopesH) : ClosedTorusSlopes :=
  h.map (·.toClosedTorusClassification)

end Topo.CappedTorusBridge

namespace Topo.CappedTorusBridge
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

/-- `Topo.CurveComplexContractibility.genus_two_contractible` with `curveS` replaced by ONE closed-torus
classification premise (homotopy-invariant slope, bijection with Farey vertices, `i = |det|`).
Every other parameter is unchanged. -/
theorem genus_two_contractible_of_closed_torus_single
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
    (closedSlopesH : ClosedTorusSlopesH) :
    ContractibleSpace GenusTwo.K.Realization := by
  obtain ⟨cl⟩ := closedSlopesH
  exact genus_two_contractible_of_closed_torus c1 c1r c3 c2a c2b c4i c4ls c4m hS hB
    c5e c5g c5c c5s hHcone hHL hMC hCC hBH hDCC hOCC hE hTC hSquare hPower hHatcher
    curveG curveP curveC curveA curveT curveI curveB curveE diskJ boundary interiorG
    interiorB annulusC disjointA interiorE parallel (closedTorusCurveBaer_of_H cl)
    ⟨cl.toClosedTorusClassification⟩

end Topo.CappedTorusBridge
