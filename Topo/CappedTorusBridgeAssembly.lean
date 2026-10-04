import Topo.CappedTorusBridgeIntersection
import Topo.CurveComplexContractibilityStandard

/-! Assembly: the closed-torus classification (a closed-surface textbook statement) together
with the bridge of this development produces `GenusTwoInputs.TorusSlopes`; replacing the
parameter `curveS` of `Topo.CurveComplexContractibility.genus_two_contractible`. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open SurfaceCurves

/-- CLOSED-TORUS CLASSIFICATION (textbook input, a statement about `T² = (ℝ/ℤ)²` only):
isotopy classes of essential unoriented simple closed curves of the standard torus
correspond to primitive integral vectors modulo sign (Farey vertices) and the geometric
intersection number is `|det|`.

Sources for topological ambient Baer: Epstein (1966), Theorem 2.1 and Appendix A1
first; Farb--Margalit Propositions 1.10--1.11 are secondary smooth-model references
(the torus case is only called similar). Classification uses Farb--Margalit
Propositions 1.4--1.5, p. 27, and Epstein Theorem 1.7 for non-disk-bounding
essentiality. Farb--Margalit §1.2.3, p. 29 gives the smooth determinant formula.
For the topological infimum, the named source-conversion sub-claim
CT-TopologicalDeterminantLowerBound states that every finite topologically transverse
pair has |c ∩ d| ≥ |det|: local normal-crossing indices are ±1 and sum to det.
Linear representatives give the opposite inequality with valid crossing charts.
This lower-bound conversion is recorded in the dependency ledger, not proved in Lean.
This is the same shape as `TorusSlopes` but for the CLOSED torus; it says nothing about the
one-holed torus, its boundary, or the capping disk. -/
structure ClosedTorusClassification where
  slope : Class CappedTorusModel.StandardTorus ≃ Topo.Farey.Vertex
  formula : ∀ a b : Class CappedTorusModel.StandardTorus,
    intersection a b = ((Topo.Farey.det (slope a).1 (slope b).1).natAbs : ℕ∞)

def ClosedTorusSlopes : Prop := Nonempty ClosedTorusClassification

section Assembly
variable (hJ : GenusTwoSphereClassical.Jordan) (hT : GenusTwoInputs.TorusDichotomy)

/-- a chosen nonperipheral representative of a vertex -/
def rep (a : OneHoledTorus.Vertex) : Curve OneHoledTorus.Space := Classical.choose a.2

theorem rep_spec (a : OneHoledTorus.Vertex) :
    classOf (rep a) = a.1 ∧ OneHoledTorus.Proper (rep a) := Classical.choose_spec a.2

/-- the class of the image in the closed torus -/
def toClosed (a : OneHoledTorus.Vertex) : Class CappedTorusModel.StandardTorus :=
  classOf (standardCurve hJ hT (rep a) (rep_spec a).2)

variable (hE : StandardSubsurfaceCurves.InteriorCurveBaer) (hBP : StandardSubsurfaceCurves.BoundaryPreservation)
  (hC : ClosedTorusCurveBaer)

include hE hC

theorem toClosed_eq (a : OneHoledTorus.Vertex) (c : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) (h : classOf c = a.1) :
    toClosed hJ hT a = classOf (standardCurve hJ hT c hc) :=
  (standard_classOf_eq_iff hJ hT hE hC (rep a) c (rep_spec a).2 hc).mpr
    ((rep_spec a).1.trans h.symm)

theorem toClosed_injective : Function.Injective (toClosed hJ hT) := by
  intro a b h
  have h1 := (standard_classOf_eq_iff hJ hT hE hC (rep a) (rep b) (rep_spec a).2
    (rep_spec b).2).mp h
  exact Subtype.ext ((rep_spec a).1.symm.trans (h1.trans (rep_spec b).1))

theorem toClosed_surjective : Function.Surjective (toClosed hJ hT) := by
  intro g
  obtain ⟨u, rfl⟩ := exists_representative g
  obtain ⟨Ψ, hΨ, _⟩ := exists_motion_avoiding_pair hJ u u
  let u' : Curve CappedTorusModel.StandardTorus := u.mapHomeomorph (Ψ.slice 1)
  have hu'u : classOf u' = classOf u :=
    (classOf_eq_iff u' u).mpr (Isotopic.symm ⟨Ψ, rfl⟩)
  have hsu : u'.1 ⊆ CappedTorusModel.CappedPolygon.standardInclude '' OneHoledTorus.inside := fun y hy ↦ by
    rw [← fillingDisk_compl]; exact Set.disjoint_left.mp hΨ hy
  obtain ⟨c₂, hc₂, hc₂e⟩ := standard_essential_pullback u' hsu
  have hsc : standardCurve hJ hT c₂ hc₂ = u' :=
    Subtype.ext ((standardInclude_image c₂.1).symm.trans hc₂e)
  refine ⟨⟨classOf c₂, c₂, rfl, hc₂⟩, ?_⟩
  rw [toClosed_eq hJ hT hE hC ⟨classOf c₂, c₂, rfl, hc₂⟩ c₂ hc₂ rfl, hsc, hu'u]

/-- one-holed-torus vertices ≃ classes of essential curves of the closed torus -/
def closedEquiv : OneHoledTorus.Vertex ≃ Class CappedTorusModel.StandardTorus :=
  Equiv.ofBijective (toClosed hJ hT)
    ⟨toClosed_injective hJ hT hE hC, toClosed_surjective hJ hT hE hC⟩

include hBP hJ hT

theorem intersection_toClosed (a b : OneHoledTorus.Vertex) :
    intersection a.1 b.1 = intersection (toClosed hJ hT a) (toClosed hJ hT b) := by
  have h := intersection_closed_eq hJ hT hE hBP hC (rep a) (rep b) (rep_spec a).2
    (rep_spec b).2
  have ha : classOf (rep a) = a.1 := (rep_spec a).1
  have hb : classOf (rep b) = b.1 := (rep_spec b).1
  calc intersection a.1 b.1 = intersection (classOf (rep a)) (classOf (rep b)) := by
        rw [ha, hb]
    _ = intersection (toClosed hJ hT a) (toClosed hJ hT b) := h

/-- THE ASSEMBLY: `TorusSlopes` from the closed-torus classification. -/
def torusSlopes_of_closedTorus (cl : ClosedTorusClassification) :
    GenusTwoInputs.TorusSlopes where
  slope := (closedEquiv hJ hT hE hC).trans cl.slope
  formula := fun a b ↦ by
    rw [intersection_toClosed hJ hT hE hBP hC a b]
    exact cl.formula _ _

theorem torusSlopes_nonempty_of_closedTorus (h : ClosedTorusSlopes) :
    Nonempty GenusTwoInputs.TorusSlopes :=
  h.map (torusSlopes_of_closedTorus hJ hT hE hBP hC)

end Assembly

end Topo.CappedTorusBridge

namespace Topo.CappedTorusBridge
open MarkedSphere ClassicalInputs GenusTwoCoverInputs TwistClassical

/-- `Topo.CurveComplexContractibility.genus_two_contractible` with the parameter `curveS` replaced by
two closed-torus textbook statements: Baer on the closed torus and the closed-torus
classification with `i = |det|`.  Every other parameter is unchanged. -/
theorem genus_two_contractible_of_closed_torus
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
    (closedBaer : ClosedTorusCurveBaer) (closedSlopes : ClosedTorusSlopes) :
    ContractibleSpace GenusTwo.K.Realization := by
  obtain ⟨cl⟩ := closedSlopes
  exact Topo.CurveComplexContractibility.genus_two_contractible c1 c1r c3 c2a c2b c4i c4ls c4m hS hB
    c5e c5g c5c c5s hHcone hHL hMC hCC hBH hDCC hOCC hE hTC hSquare hPower hHatcher
    curveG curveP curveC curveA curveT curveI curveB curveE diskJ boundary interiorG
    interiorB annulusC disjointA interiorE parallel
    (torusSlopes_of_closedTorus c2a curveT interiorE boundary closedBaer cl)

end Topo.CappedTorusBridge
