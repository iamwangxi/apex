import Topo.CappedTorusBridgeSurface

/-! Nonperipheral essential circles stay essential after capping.
This uses the existing torus dichotomy, not a slope classification. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open SurfaceCurves CappedTorusModel.CappedPolygon

theorem cap_complement_preconnected (Z : Set OneHoledTorus.Space)
    (hZi : Z ⊆ OneHoledTorus.inside) (hZ : IsPreconnected Zᶜ) :
    IsPreconnected (capInclude '' Z)ᶜ := by
  have hd : Disjoint (capInclude '' Z) (Set.range filling) := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hy
    have hi : capInclude x ∈ capInclude '' OneHoledTorus.inside :=
      ⟨x, hZi hx, rfl⟩
    rw [capInclude_inside_eq] at hi
    rw [filling_range] at hy
    change 1 / 2 < radius (capInclude x) at hi
    change radius (capInclude x) ≤ 1 / 2 at hy
    exact (not_le_of_gt hi) hy
  have he : (capInclude '' Zᶜ) ∪ Set.range filling = (capInclude '' Z)ᶜ := by
    rw [Set.image_compl_eq_range_sdiff_image capInclude_injective]
    ext y
    have hc : y ∈ Set.range capInclude ∨ y ∈ Set.range filling := by
      rw [← Set.mem_union, capped_cover]
      trivial
    have hn : y ∈ capInclude '' Z → y ∉ Set.range filling :=
      fun hy ↦ Set.disjoint_left.mp hd hy
    simp only [Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
    tauto
  have hp : IsPreconnected (capInclude '' Zᶜ) :=
    hZ.image _ capInclude_continuous.continuousOn
  have hq : IsPreconnected (Set.range filling) :=
    isPreconnected_range filling_continuous
  let x := OneHoledTorus.projection (OneHoledTorus.innerPoint 1)
  have hxb : x ∈ OneHoledTorus.boundary := ⟨1, rfl⟩
  have hxn : x ∉ Z := fun hx ↦ hZi hx hxb
  have hxf : capInclude x ∈ Set.range filling :=
    ⟨GenusTwo.boundaryPoint 1, rfl⟩
  rw [← he]
  exact hp.union' ⟨capInclude x, ⟨x, hxn, rfl⟩, hxf⟩ hq

theorem proper_capped_not_boundsDisk
    (hJ : GenusTwoSphereClassical.Jordan) (hT : GenusTwoInputs.TorusDichotomy)
    (c : Curve OneHoledTorus.Space) (hc : OneHoledTorus.Proper c) :
    ¬ BoundsDisk (capInclude '' c.1) := by
  have hn : IsPreconnected c.1ᶜ := (hT c hc.1).resolve_left hc.2
  exact fun hb ↦ capped_boundsDisk_separates hJ hb
    (cap_complement_preconnected c.1 hc.1 hn)

def cappedCurve (hJ : GenusTwoSphereClassical.Jordan)
    (hT : GenusTwoInputs.TorusDichotomy)
    (c : Curve OneHoledTorus.Space) (hc : OneHoledTorus.Proper c) : Curve Space :=
  ⟨capInclude '' c.1, by
    obtain ⟨w⟩ := c.2.1
    exact ⟨⟨capInclude ∘ w.param,
      capInclude_isClosedEmbedding.isEmbedding.comp w.embedding,
      by simp only [Set.range_comp, w.image]⟩⟩,
      proper_capped_not_boundsDisk hJ hT c hc⟩

end Topo.CappedTorusBridge
