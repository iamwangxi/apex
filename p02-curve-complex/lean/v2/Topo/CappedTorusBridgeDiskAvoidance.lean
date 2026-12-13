import Topo.CappedTorusBridgeClasses
import Topo.SubsurfaceIntersectionProof

/-! The curve motion obtained after radial retraction stays away from the
WHOLE closed filling disk, including its boundary. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open SurfaceCurves CappedTorusModel.CappedPolygon

theorem inside_disjoint_filling {Z : Set OneHoledTorus.Space}
    (hZ : Z ⊆ OneHoledTorus.inside) :
    Disjoint (capInclude '' Z) (Set.range filling) := by
  apply Set.disjoint_left.mpr
  rintro y ⟨x, hx, rfl⟩ hy
  have hi : capInclude x ∈ capInclude '' OneHoledTorus.inside := ⟨x, hZ hx, rfl⟩
  rw [capInclude_inside_eq] at hi
  rw [filling_range] at hy
  exact (not_le_of_gt (show 1 / 2 < radius (capInclude x) from hi)) hy

theorem closed_isotopy_avoids_whole_disk
    (hT : GenusTwoInputs.TorusDichotomy) (hE : StandardSubsurfaceCurves.InteriorCurveBaer)
    (hBP : StandardSubsurfaceCurves.BoundaryPreservation) (c d : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d)
    (h : Isotopic (standardInclude '' c.1) (standardInclude '' d.1)) :
    ∃ K : Motion OneHoledTorus.Space, K.slice 1 '' c.1 = d.1 ∧
      ∀ t, Disjoint (standardInclude '' (K.slice t '' c.1))
        (standardHomeomorph '' Set.range filling) := by
  obtain ⟨K, hK⟩ := hE c d hc.1 hd.1 (closed_isotopy_freeHomotopic hT c d hc hd h)
  refine ⟨K, hK, ?_⟩
  intro t
  have hi := (StandardSubsurfaceCurves.proper_homeomorph hBP c hc (K.slice t)).1
  rw [standardInclude_image]
  exact (inside_disjoint_filling hi).image standardHomeomorph.injective.injOn
    (Set.subset_univ _) (Set.subset_univ _)

end Topo.CappedTorusBridge
