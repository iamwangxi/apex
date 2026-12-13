import Topo.SurfaceCurveClasses
import Topo.FareyProjective
import Topo.SphereCompatibility
import Mathlib.Topology.Homotopy.Basic

/-! Frozen classical propositions, NOT proofs or assumed constants.
The local sources, scope, and literal-truth audit are in the dependency ledger
None of the paper's numbered lemmas is an input here.
-/
noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.SurfaceCurves
universe u
variable {X : Type u} [TopologicalSpace X]

/-- Boundary parallelism is an embedded ANNULUS, not ambient isotopy
from an interior curve to the boundary of a manifold with boundary. -/
def AnnulusBetween (Z W : Set X) : Prop :=
  ∃ f : Circle × unitInterval → X, IsEmbedding f ∧
    Set.range (fun z ↦ f (z, 0)) = Z ∧ Set.range (fun z ↦ f (z, 1)) = W

def FreeHomotopic (Z W : Set X) : Prop :=
  ∃ a : CircleWitness Z, ∃ b : CircleWitness W,
    Nonempty (ContinuousMap.Homotopy
      ⟨a.param, a.embedding.continuous⟩ ⟨b.param, b.embedding.continuous⟩)

def diskInterior : Set GenusTwo.Disk := {z | ‖z.1‖ < 1}
def halfBoundary (sign : ℝ) (t : unitInterval) : GenusTwo.Disk :=
  GenusTwo.boundaryPoint (Circle.exp (sign * Real.pi * (t : ℝ)))

def EmptyBigon (Z W : Set X) : Prop :=
  ∃ f : GenusTwo.Disk → X, IsEmbedding f ∧
    Set.range (fun t ↦ f (halfBoundary 1 t)) ⊆ Z ∧
    Set.range (fun t ↦ f (halfBoundary (-1) t)) ⊆ W ∧
    Disjoint (f '' diskInterior) (Z ∪ W)

end Topo.SurfaceCurves

namespace Topo.OneHoledTorus
open GenusTwo

/-- A circular square with its four OUTER arcs paired a b a⁻¹ b⁻¹;
the inner circle of radius 1/2 is left unglued. -/
abbrev Annulus := {z : ℂ // 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1}
def outerPoint (z : Circle) : Annulus := ⟨(z : ℂ), by
  simp only [Circle.norm_coe]
  norm_num⟩
def innerPoint (z : Circle) : Annulus := ⟨(1 / 2 : ℝ) • (z : ℂ), by
  simp only [norm_smul, Circle.norm_coe, mul_one]
  norm_num⟩
def edge (k : Fin 4) (t : unitInterval) : Annulus :=
  outerPoint (Circle.exp (2 * Real.pi * ((k : ℝ) + (t : ℝ)) / 4))
def edgeRelation (x y : Annulus) : Prop :=
  ∃ j : Fin 2, ∃ t : unitInterval,
    x = edge ⟨j.val, by omega⟩ t ∧
    y = edge ⟨j.val + 2, by omega⟩ (unitInterval.symm t)
def polygonSetoid : Setoid Annulus := Relation.EqvGen.setoid edgeRelation
abbrev Space := Quotient polygonSetoid
def projection : Annulus → Space := Quotient.mk polygonSetoid
def boundary : Set Space := Set.range (fun z : Circle ↦ projection (innerPoint z))
def inside : Set Space := boundaryᶜ

open SurfaceCurves
def Proper (c : Curve Space) : Prop := c.1 ⊆ inside ∧ ¬ AnnulusBetween c.1 boundary
abbrev Vertex := {a : Class Space // ∃ c : Curve Space, classOf c = a ∧ Proper c}

end Topo.OneHoledTorus

namespace Topo.GenusTwo
open SurfaceCurves

/-- Two OPEN complementary components and their CLOSED intrinsic surfaces.
The closure is a one-holed torus, not an open torus or a disk. -/
structure Cut (a : Curve) where
  side : Bool → Set Space
  open_side : ∀ b, IsOpen (side b)
  connected_side : ∀ b, IsConnected (side b)
  disjoint : Disjoint (side false) (side true)
  cover : side false ∪ side true = a.1ᶜ
  chart : ∀ b, OneHoledTorus.Space ≃ₜ closure (side b)
  boundary : ∀ b,
    Subtype.val '' (chart b '' OneHoledTorus.boundary) = a.1
  inside : ∀ b,
    Subtype.val '' (chart b '' OneHoledTorus.inside) = side b
  closure_inter : closure (side false) ∩ closure (side true) = a.1
  closure_cover : closure (side false) ∪ closure (side true) = Set.univ

def Cut.include {a : Curve} (D : Cut a) (b : Bool) : OneHoledTorus.Space → Space :=
  Subtype.val ∘ D.chart b

theorem Cut.include_embedding {a : Curve} (D : Cut a) (b : Bool) :
    IsEmbedding (D.include b) := IsEmbedding.subtypeVal.comp (D.chart b).isEmbedding

theorem Cut.include_inside {a : Curve} (D : Cut a) (b : Bool) :
    D.include b '' OneHoledTorus.inside = D.side b := by
  simpa only [Cut.include, Set.image_image, Function.comp_def] using D.inside b

theorem Cut.include_boundary {a : Curve} (D : Cut a) (b : Bool) :
    D.include b '' OneHoledTorus.boundary = a.1 := by
  simpa only [Cut.include, Set.image_image, Function.comp_def] using D.boundary b

end Topo.GenusTwo

namespace Topo.GenusTwoInputs
open SurfaceCurves GenusTwo

/-- M: topological regularity of the specified polygon. Orientation and the
genus computation from the edge word are discussed separately in the report;
this proposition does not pretend that Mathlib has an orientability class. -/
def PolygonRegularity : Prop :=
  T2Space Space ∧ ConnectedSpace Space ∧ Nonempty (ChartedSpace ℂ Space)

/-- G: finite topological normal-crossing representatives, including a=b. -/
def GeneralPosition : Prop :=
  ∀ a b : Vertex, (intersectionSpectrum a b).Nonempty

/-- P: parity for EVERY finite transverse pair, not just one selected pair.
This suffices in place of introducing a formal singular-homology pairing. -/
def SeparatingParity : Prop :=
  ∀ c d : Curve, Transverse c.1 d.1 → Separates c.1 → Even (c.1 ∩ d.1).ncard

/-- B: classical bigon criterion on the CLOSED surface, for essential curves. -/
def BigonCriterion : Prop :=
  ∀ c d : Curve, Transverse c.1 d.1 →
    (intersection (classOf c) (classOf d) = ((c.1 ∩ d.1).ncard : ℕ∞) ↔
      ¬ EmptyBigon c.1 d.1)

/-- E: Baer--Epstein, with existential choices of circle parameters;
neither an orientation nor a basepoint survives. -/
def ClosedCurveBaer : Prop :=
  ∀ c d : Curve, FreeHomotopic c.1 d.1 → Isotopic c.1 d.1

/-- A: the annulus-to-ambient-isotopy consequence, on the CLOSED surface only. -/
def AnnulusIsotopy : Prop :=
  ∀ c d : Curve, AnnulusBetween c.1 d.1 → Isotopic c.1 d.1

/-- C: classification: essential separating circles in closed genus two
cut into two one-holed tori; there are no disk sides. -/
def SeparatingCut : Prop := ∀ a : Curve, Separates a.1 → Nonempty (Cut a)

/-- R: pull a literal essential curve inside a subsurface back through its
embedding. A disk in the torus would give a disk in the closed surface. -/
def SubsurfacePullback : Prop :=
  ∀ (a c : Curve) (D : Cut a) (b : Bool), c.1 ⊆ D.side b →
    ∃ d : SurfaceCurves.Curve OneHoledTorus.Space,
      d.1 ⊆ OneHoledTorus.inside ∧ D.include b '' d.1 = c.1

/-- T: all essential interior curves in a one-holed torus: boundary parallel
or with connected complement. Disk-bounding curves were already excluded. -/
def TorusDichotomy : Prop :=
  ∀ d : SurfaceCurves.Curve OneHoledTorus.Space, d.1 ⊆ OneHoledTorus.inside →
    AnnulusBetween d.1 OneHoledTorus.boundary ∨ IsPreconnected d.1ᶜ

/-- S: primitive integral vectors MODULO SIGN (FareyAndDeletion normalizes the sign).
The equivalence is existential; no arbitrary parametrization is required to
have a fixed signed slope. The diagonal formula is included and equals zero. -/
structure TorusSlopes where
  slope : OneHoledTorus.Vertex ≃ Topo.Farey.Vertex
  formula : ∀ c d : OneHoledTorus.Vertex,
    intersection c.1 d.1 =
      ((Topo.Farey.det (slope c).1 (slope d).1).natAbs : ℕ∞)

def TorusSlopeClassification : Prop := Nonempty TorusSlopes

/-- I: incompressibility of the cut inclusions for NONPERIPHERAL curves. -/
def IncompressibleEssential : Prop :=
  ∀ (a : Curve) (D : Cut a) (b : Bool)
    (c : SurfaceCurves.Curve OneHoledTorus.Space), OneHoledTorus.Proper c →
    ¬ BoundsDisk (D.include b '' c.1)

/-- L: standard isotopy localization for incompressible subsurfaces;
the peripheral exception is excluded by Proper. It is a statement about
individual curves, not a link or a simplicial equivalence. -/
def IncompressibleIsotopy : Prop :=
  ∀ (a : Curve) (D : Cut a) (b e : Bool)
    (c d : SurfaceCurves.Curve OneHoledTorus.Space),
    OneHoledTorus.Proper c → OneHoledTorus.Proper d →
    (Isotopic (D.include b '' c.1) (D.include e '' d.1) ↔
      b = e ∧ Isotopic c.1 d.1)

/-- N: the intrinsic and ambient minima agree inside an incompressible
one-holed torus. Literal representatives and essentiality are explicit. -/
def SubsurfaceIntersection : Prop :=
  ∀ (a : Curve) (D : Cut a) (b : Bool)
    (c d : SurfaceCurves.Curve OneHoledTorus.Space) (u v : Curve),
    OneHoledTorus.Proper c → OneHoledTorus.Proper d →
    u.1 = D.include b '' c.1 → v.1 = D.include b '' d.1 →
    intersection (classOf u) (classOf v) = intersection (classOf c) (classOf d)

end Topo.GenusTwoInputs

namespace Topo.GenusTwoSphereInputs
open MarkedSphere

/-- Correct proper-arc homotopy: the interior avoids ALL six marks at EVERY
time. Endpoint direction is free; compatible endpoint order is existential. -/
def ProperHomotopic (Z W : Set MarkedSphere.Space) : Prop :=
  ∃ a : SegmentWitness Z, ∃ b : SegmentWitness W,
    a.first = b.first ∧ a.last = b.last ∧
    ∃ H : C(unitInterval × unitInterval, MarkedSphere.Space),
      (∀ s, H (s, 0) = a.param s) ∧ (∀ s, H (s, 1) = b.param s) ∧
      (∀ t, H (0, t) = mark a.first) ∧ (∀ t, H (1, t) = mark a.last) ∧
      ∀ s t, s ≠ 0 → s ≠ 1 → H (s, t) ∉ marks

def ProperArcBaer : Prop :=
  ∀ Z W, ProperHomotopic Z W → AmbientIsotopic marks Z W

theorem proper_homotopy_refl {Z : Set MarkedSphere.Space} (a : SegmentWitness Z) :
    ProperHomotopic Z Z := by
  refine ⟨a, a, rfl, rfl, ⟨fun p ↦ a.param p.1,
    a.continuous.comp continuous_fst⟩, ?_⟩
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ a.start, fun _ ↦ a.finish,
    fun s _ hs0 hs1 ↦ a.avoids s hs0 hs1⟩

end Topo.GenusTwoSphereInputs
