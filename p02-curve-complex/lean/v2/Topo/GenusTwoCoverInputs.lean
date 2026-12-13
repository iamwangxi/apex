import Topo.SeparatingCurveGeometry

/-! Classical branched-cover and mapping-class inputs for a topological
route to Proposition 6.1. Curve dictionaries and intersection formulas
are intentionally NOT fields of this input specification.
-/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs
open GenusTwo SurfaceCurves
abbrev Sphere := MarkedSphere.Space

/-- Evenly covered open set, with the two sheets explicitly indexed by Bool. -/
structure TwoSheetChart (p : C(Space, Sphere)) (x : Sphere) where
  region : Set Sphere
  open_region : IsOpen region
  contains : x ∈ region
  avoids : Disjoint region MarkedSphere.marks
  chart : (p ⁻¹' region) ≃ₜ (region × Bool)
  projection_eq : ∀ y : p ⁻¹' region, (chart y).1.1 = p y.1

/-- Both chart domains are OPEN. The model is exactly z ↦ z²;
no claim is made that the closures of arbitrary chart domains are disks. -/
structure BranchChart (p : C(Space, Sphere)) (w : Space) (b : Sphere) where
  upstairs : Set Space
  downstairs : Set Sphere
  open_upstairs : IsOpen upstairs
  open_downstairs : IsOpen downstairs
  contains_w : w ∈ upstairs
  contains_b : b ∈ downstairs
  source : upstairs ≃ₜ ℂ
  target : downstairs ≃ₜ ℂ
  center_source : source ⟨w, contains_w⟩ = 0
  center_target : target ⟨b, contains_b⟩ = 0
  maps : Set.MapsTo p upstairs downstairs
  square : ∀ y : upstairs, target ⟨p y.1, maps y.2⟩ = (source y) ^ 2

/-- A connected degree-two fully ramified cover of the actual six-mark sphere.
The fixed polygon is its total space, not a variable abstract curve complex. -/
structure Cover where
  p : C(Space, Sphere)
  deck : Space ≃ₜ Space
  deck_square : ∀ x, deck (deck x) = x
  surjective : Function.Surjective p
  fibers : ∀ x y, p x = p y ↔ y = x ∨ y = deck x
  fixed_iff : ∀ x, deck x = x ↔ p x ∈ MarkedSphere.marks
  regular : GenusTwoInputs.PolygonRegularity
  unbranched : ∀ x, x ∉ MarkedSphere.marks → Nonempty (TwoSheetChart p x)
  ramified : ∀ j : MarkedSphere.Mark,
    ∃ w, p w = MarkedSphere.mark j ∧ Nonempty (BranchChart p w (MarkedSphere.mark j))

/-- H: covering existence and transport to the polygon, by classification
and Riemann--Hurwitz, with ALL six labelled branch points. -/
def CoverExists : Prop := Nonempty Cover

abbrev PuncturedSphere := {x : Sphere // x ∉ MarkedSphere.marks}
abbrev Cover.UnbranchedTotal (C : Cover) := {x : Space // C.p x ∉ MarkedSphere.marks}

def Cover.unbranchedProjection (C : Cover) : C(C.UnbranchedTotal, PuncturedSphere) where
  toFun x := ⟨C.p x.1, x.2⟩
  continuous_toFun := (C.p.continuous.comp continuous_subtype_val).subtype_mk _

/-- HL: the ordinary covering homotopy lifting theorem, with an initial lift
specified on the WHOLE parameter space. Mark avoidance holds at all times
because the homotopy takes values in the punctured sphere subtype.
No extension across branch points or ambient-isotopy lifting is an input. -/
def UnbranchedHomotopyLifting : Prop :=
  ∀ (C : Cover) (Y : Type) [TopologicalSpace Y]
    (H : C(unitInterval × Y, PuncturedSphere)) (f : C(Y, C.UnbranchedTotal)),
    (∀ y, C.unbranchedProjection (f y) = H (0, y)) →
      ∃! F : C(unitInterval × Y, C.UnbranchedTotal),
        (∀ y, F (0, y) = f y) ∧
          ∀ t y, C.unbranchedProjection (F (t, y)) = H (t, y)

def FiberPreserving (C : Cover) (f : Space ≃ₜ Space) : Prop :=
  ∃ g : Sphere ≃ₜ Sphere, g '' MarkedSphere.marks = MarkedSphere.marks ∧
    ∀ x, C.p (f x) = g (C.p x)

def IsotopicToIdentity (f : Space ≃ₜ Space) : Prop :=
  ∃ H : Motion Space, H.slice 1 = f

/-- BH: the Birman--Hilden property for a fully ramified regular double cover
with χ(total)=-2. Only HOMEOMORPHISMS are involved; no curve descent is
asserted, and the upstairs isotopy is NOT required to fix Weierstrass points. -/
def BirmanHilden : Prop :=
  ∀ (C : Cover) (f : Space ≃ₜ Space), FiberPreserving C f →
    IsotopicToIdentity f → ∃ H : Motion Space,
      H.slice 1 = f ∧ ∀ t, FiberPreserving C (H.slice t)

/-- MC: every (possibly orientation-reversing) genus-two mapping class has
a symmetric representative. The reversing case follows by composition
with one symmetric reflection from the preserving version SMod=Mod. -/
def SymmetricMappingClasses : Prop :=
  ∀ (C : Cover) (f : Space ≃ₜ Space),
    ∃ H : Motion Space, FiberPreserving C (f.trans (H.slice 1))

/-- CC: classification of topological types of essential circles in genus
two. Same separation type is the ONLY required condition in genus two. -/
def ChangeCoordinates : Prop :=
  ∀ c d : Curve, (Separates c.1 ↔ Separates d.1) →
    ∃ f : Space ≃ₜ Space, f '' c.1 = d.1

theorem deck_over (C : Cover) (x : Space) : C.p (C.deck x) = C.p x :=
  ((C.fibers x (C.deck x)).mpr (Or.inr rfl)).symm

theorem branch_fiber_unique (C : Cover) (j : MarkedSphere.Mark) :
    ∃! w, C.p w = MarkedSphere.mark j := by
  obtain ⟨w, hw⟩ := C.surjective (MarkedSphere.mark j)
  refine ⟨w, hw, ?_⟩
  intro x hx
  have hd : C.deck w = w := (C.fixed_iff w).mpr ⟨j, hw.symm⟩
  rcases (C.fibers w x).mp (hw.trans hx.symm) with h | h
  · exact h
  · exact h.trans hd

theorem nonbranch_fiber_pair (C : Cover) (x : Space)
    (hx : C.p x ∉ MarkedSphere.marks) :
    C.deck x ≠ x ∧ C.p ⁻¹' {C.p x} = {x, C.deck x} := by
  refine ⟨fun h ↦ hx ((C.fixed_iff x).mp h), ?_⟩
  ext y
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · intro h
    exact (C.fibers x y).mp h.symm
  · intro h
    exact ((C.fibers x y).mpr h).symm

end Topo.GenusTwoCoverInputs
