import Topo.SeparatingLink
import Topo.GenusTwoSphereComplex
import Topo.ClassicalInputExamples

/-! Honest examples: actual polygon identifications and proper sphere
homotopies, plus concrete arithmetic specializations of the slope input.
They do not purport to inhabit the full classical package.
-/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCurveExamples

def halfTime : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

theorem first_edge_pair :
    GenusTwo.projection (GenusTwo.edge 0 halfTime) =
      GenusTwo.projection (GenusTwo.edge 2 (unitInterval.symm halfTime)) :=
  GenusTwo.paired_edges 0 halfTime

theorem actual_proper_arc_homotopy :
    GenusTwoSphereInputs.ProperHomotopic (Set.range ClassicalInputs.quarterParam)
      (Set.range ClassicalInputs.quarterParam) :=
  GenusTwoSphereInputs.proper_homotopy_refl ClassicalInputs.quarterWitness

/-- Parameter reversal keeps the actual subset; directions are auxiliary. -/
theorem quarter_reversal_same_subset :
    Set.range (ClassicalInputs.quarterParam ∘ unitInterval.symm) =
      Set.range ClassicalInputs.quarterParam := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨unitInterval.symm t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨unitInterval.symm t, by simp⟩

def halfSlope : Topo.Farey.Vertex :=
  ⟨(1, 2), ⟨⟨(0, 1), by norm_num [Topo.Farey.det]⟩,
    by norm_num [Topo.Farey.Normalized]⟩⟩

theorem slope_intersection_one (S : GenusTwoInputs.TorusSlopes) :
    SurfaceCurves.intersection (S.slope.symm Topo.Farey.zero).1
      (S.slope.symm Topo.Farey.infinity).1 = 1 := by
  rw [S.formula]
  simp only [Equiv.apply_symm_apply]
  norm_num [Topo.Farey.zero, Topo.Farey.infinity, Topo.Farey.det]

theorem slope_intersection_two (S : GenusTwoInputs.TorusSlopes) :
    SurfaceCurves.intersection (S.slope.symm Topo.Farey.infinity).1
      (S.slope.symm halfSlope).1 = 2 := by
  rw [S.formula]
  simp only [Equiv.apply_symm_apply]
  norm_num [Topo.Farey.infinity, halfSlope, Topo.Farey.det]

theorem slope_self_intersection_zero (S : GenusTwoInputs.TorusSlopes)
    (v : OneHoledTorus.Vertex) : SurfaceCurves.intersection v.1 v.1 = 0 := by
  rw [S.formula]
  simp [Topo.Farey.det, mul_comm]

/-- A pair with identical endpoints is excluded in X regardless of whether
it has disjoint interiors. No identification of the two classes is made. -/
theorem same_endpoints_not_X_adjacent (a b : GenusTwoSphere.Vertex)
    (h : a.1.ends = b.1.ends) : ¬ GenusTwoSphere.Adjacent a b := fun he ↦ he.2 h

end Topo.GenusTwoCurveExamples
