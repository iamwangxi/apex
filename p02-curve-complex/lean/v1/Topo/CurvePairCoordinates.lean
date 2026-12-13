import Topo.LiftForwardAdjacencyClassAdjacency

/-! Classical surface classification inputs for ORDERED pairs.  These
propositions involve no cover, branch points, arcs, symmetric representatives,
or minimum-position conclusion.  Their cut-and-glue truth arguments are in
the dependency ledger  CC for individual curves does not imply these interfaces. -/
noncomputable section
open Set Topology

namespace Topo.LiftReverseAdjacency
open SurfaceCurves GenusTwoCoverInputs

/-- DCC: two distinct isotopy classes of disjoint nonseparating circles in
closed genus two have connected four-holed-sphere complement.  Classification
with labelled boundary and collar gluing gives ONE map of the ordered pair. -/
def DisjointPairCoordinates : Prop :=
  ∀ c d e f : GenusTwo.Curve,
    ¬ Separates c.1 → ¬ Separates d.1 →
    ¬ Separates e.1 → ¬ Separates f.1 →
    classOf c ≠ classOf d → classOf e ≠ classOf f →
    Disjoint c.1 d.1 → Disjoint e.1 f.1 →
    ∃ h : GenusTwo.Space ≃ₜ GenusTwo.Space,
      h '' c.1 = e.1 ∧ h '' d.1 = f.1

/-- OCC: a single genuine crossing gives a one-holed-torus regular
neighborhood with a labelled two-loop spine.  Its complement is another
one-holed torus.  The homeomorphism carries BOTH labelled circles. -/
def CrossingPairCoordinates : Prop :=
  ∀ c d e f : GenusTwo.Curve,
    ¬ Separates c.1 → ¬ Separates d.1 →
    ¬ Separates e.1 → ¬ Separates f.1 →
    Transverse c.1 d.1 → Transverse e.1 f.1 →
    (c.1 ∩ d.1).ncard = 1 → (e.1 ∩ f.1).ncard = 1 →
    ∃ h : GenusTwo.Space ≃ₜ GenusTwo.Space,
      h '' c.1 = e.1 ∧ h '' d.1 = f.1

/-- Only the arithmetic step in the disconnected-cut argument: with two
two-boundary components, genus sum one forces an annular component.  This
does not claim that the topological cutting construction is formalized. -/
theorem disconnected_cut_genus_zero (g h : ℕ) (he : g + h = 1) :
    g = 0 ∨ h = 0 := by omega

theorem four_boundary_genus_zero (g : ℕ)
    (he : (2 : ℤ) - 2 * g - 4 = -2) : g = 0 := by omega

theorem one_boundary_complement_genus_one (g : ℕ)
    (he : (2 : ℤ) - 2 * g - 1 = -1) : g = 1 := by omega

end Topo.LiftReverseAdjacency
