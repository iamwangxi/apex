import Topo.CappedTorusStandardTorus

/-! The literal inside of the one-holed torus is an open subspace of the
closed standard torus. -/
noncomputable section
open Set Topology
namespace Topo.CappedTorusModel.CappedPolygon

theorem filling_boundary_eq :
    filling '' GenusTwo.diskBoundary = {y | radius y = 1 / 2} := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change ‖x.1‖ = 1 at hx
    change ‖(fillingPoint x).1‖ = 1 / 2
    rw [fillingPoint_norm, hx]
  · intro hy
    have hle : y ∈ Set.range filling := by
      rw [filling_range]
      exact hy.le
    obtain ⟨x, rfl⟩ := hle
    have hx : x ∈ GenusTwo.diskBoundary := by
      change ‖x.1‖ = 1
      change ‖(fillingPoint x).1‖ = 1 / 2 at hy
      rw [fillingPoint_norm] at hy
      linarith
    exact ⟨x, hx, rfl⟩

theorem capInclude_boundary_eq :
    capInclude '' OneHoledTorus.boundary = {y | radius y = 1 / 2} := by
  rw [← filling_image_boundary, filling_boundary_eq]

theorem capInclude_inside_eq :
    capInclude '' OneHoledTorus.inside = {y | 1 / 2 < radius y} := by
  rw [OneHoledTorus.inside, Set.image_compl_eq_range_sdiff_image capInclude_injective,
    capInclude_range, capInclude_boundary_eq]
  ext y
  change (1 / 2 ≤ radius y ∧ radius y ≠ 1 / 2) ↔ 1 / 2 < radius y
  constructor
  · intro h
    exact lt_of_le_of_ne h.1 h.2.symm
  · intro h
    exact ⟨h.le, h.ne'⟩

def insideInclude : OneHoledTorus.inside → Space := capInclude ∘ Subtype.val

theorem insideInclude_isOpenEmbedding : IsOpenEmbedding insideInclude := by
  refine ⟨capInclude_isClosedEmbedding.isEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  have hr : Set.range insideInclude = capInclude '' OneHoledTorus.inside := by
    simp only [insideInclude, Set.range_comp, Subtype.range_coe_subtype]
    rfl
  rw [hr, capInclude_inside_eq]
  exact isOpen_lt continuous_const radius_continuous

def standardInclude : OneHoledTorus.Space → Topo.CappedTorusModel.StandardTorus :=
  standardHomeomorph ∘ capInclude

theorem standardInclude_isClosedEmbedding : IsClosedEmbedding standardInclude :=
  standardHomeomorph.isClosedEmbedding.comp capInclude_isClosedEmbedding

def standardInsideInclude : OneHoledTorus.inside → Topo.CappedTorusModel.StandardTorus :=
  standardHomeomorph ∘ insideInclude

theorem standardInsideInclude_isOpenEmbedding : IsOpenEmbedding standardInsideInclude :=
  standardHomeomorph.isOpenEmbedding.comp insideInclude_isOpenEmbedding

end Topo.CappedTorusModel.CappedPolygon
