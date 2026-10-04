import Topo.SeparatingCurveGeometry
import Topo.BranchedArcLiftSurfaceInvariance

/-!
# Smaller classical surface theorems used by StandardSubsurfaceCurves

These are propositions, with no supplied proofs. None mentions a cut,
an inclusion of a subsurface, or equality of intrinsic and ambient minima.
Precise source locations and the scope of the specializations are recorded
in the dependency ledger
-/

noncomputable section
open Set Topology

namespace Topo.StandardSubsurfaceCurves
open SurfaceCurves

abbrev Cylinder := Circle × unitInterval
def cylinderInterior : Set Cylinder := {p | p.2 ≠ 0 ∧ p.2 ≠ 1}
def cylinderEnd (t : unitInterval) : Set Cylinder := Set.range (fun z : Circle ↦ (z, t))

/-- Intrinsic manifold boundary is invariant under homeomorphisms, for
example by local homology (Hatcher, pp. 126 and 440). Application to the fixed
quotient still requires certification of its surface structure and that the
specified inner circle is its intrinsic boundary; conventions alone do not
certify the Lean quotient. -/
def BoundaryPreservation : Prop :=
  ∀ h : OneHoledTorus.Space ≃ₜ OneHoledTorus.Space,
    h '' OneHoledTorus.boundary = OneHoledTorus.boundary

/-- General position for two interior non-disk-bounding circles, including
equal and peripheral classes. This is a standard consequence of Epstein
(1966), Appendix A1, followed by PL general position, rather than a direct
specialization of the whole Theorem 2.1. It supplies a finite transverse pair,
not a minimum. Exact quotient-model certification remains required. -/
def InteriorGeneralPosition : Prop :=
  ∀ c d : Curve OneHoledTorus.Space,
    c.1 ⊆ OneHoledTorus.inside → d.1 ⊆ OneHoledTorus.inside →
    (intersectionSpectrum (classOf c) (classOf d)).Nonempty

/-- The usual bigon criterion on the surface with boundary, restricted to
interior circles. Farb--Margalit, Proposition 1.7 and Lemma 1.8. The precise
bridge requires simultaneous tameness of the finite transverse pair,
Baer--Epstein identification of free-homotopy and ambient-isotopy classes,
and innermost empty-bigon extraction; single-circle A1 alone is insufficient. -/
def InteriorBigonCriterion : Prop :=
  ∀ c d : Curve OneHoledTorus.Space,
    c.1 ⊆ OneHoledTorus.inside → d.1 ⊆ OneHoledTorus.inside →
    Transverse c.1 d.1 →
    (intersection (classOf c) (classOf d) = ((c.1 ∩ d.1).ncard : ℕ∞) ↔
      ¬ EmptyBigon c.1 d.1)

/-- Jordan--Schoenflies in a closed disk, including arbitrary boundary
contact. Planar Schoenflies and connectedness of the unbounded exterior of
the standard disk keep the bounded Jordan region and its closure inside
that disk. Epstein (1966), Theorem 1.7 is related provenance; interior A1
alone does not cover circles touching the boundary. -/
def DiskSchoenflies : Prop :=
  ∀ Z : Set GenusTwo.Disk, Nonempty (CircleWitness Z) → BoundsDisk Z

/-- Baer--Epstein for interior non-disk-bounding circles on a surface with
boundary, including peripheral circles: Epstein (1966), Theorem 2.1 and A1.
An interior collar may move a boundary-contacting homotopy inward. The
essential scope of Farb--Margalit Proposition 1.10 excludes peripheral
circles, so it does not alone cover this complete interface. -/
def InteriorCurveBaer : Prop :=
  ∀ c d : Curve OneHoledTorus.Space,
    c.1 ⊆ OneHoledTorus.inside → d.1 ⊆ OneHoledTorus.inside →
    FreeHomotopic c.1 d.1 → Isotopic c.1 d.1

/-- Disjoint homotopic non-disk-bounding two-sided circles cobound an
embedded annulus: Epstein (1966), last assertion of Lemma 2.4, with tameness
performed in disjoint neighborhoods. This standard input specifies no
subsurface localization; that localization is proved in the project. -/
def DisjointIsotopicAnnulus : Prop :=
  ∀ c d : GenusTwo.Curve,
    Disjoint c.1 d.1 → Isotopic c.1 d.1 → AnnulusBetween c.1 d.1

/-- Classification of a non-disk-bounding interior circle in an annulus.
Use tameness and compact-surface classification: Farb--Margalit Theorem 1.1
and Section 1.3.1. Proposition 1.10 is not the primary justification because
its essential scope excludes annular peripheral circles. No subsurface
inclusion is present. -/
def AnnulusCircleClassification : Prop :=
  ∀ c : Curve Cylinder, c.1 ⊆ cylinderInterior →
    AnnulusBetween (cylinderEnd 0) c.1

/-- A two-sided non-disk-bounding circle has a disjoint parallel copy in its
ambient-isotopy class. Use the annular regular neighborhood of Farb--Margalit
Section 3.1.1, with topological tameness (Epstein A1) and ambient displacement.
Section 1.2.6, Proposition 1.11 supplies ambient extension, not the collar
construction. Application to the fixed quotient retains model certification. -/
def ParallelCopy : Prop :=
  ∀ c : GenusTwo.Curve, ∃ d : GenusTwo.Curve,
    Disjoint c.1 d.1 ∧ Isotopic c.1 d.1

end Topo.StandardSubsurfaceCurves
