import Topo.SubsurfaceStandardInputs
import Topo.CappedTorusBridgeSurface

/-! Boundary preservation for the literal one-holed torus, using its capped
model and the already proved two-dimensional invariance of domain. -/
noncomputable section
open Set Topology

namespace Topo.CappedBoundaryPreservation
open CappedTorusModel.CappedPolygon

/-- The open filling disk is dense in the closed filling disk. -/
theorem closure_fillingInterior :
    closure fillingInterior = Set.range filling := by
  rw [fillingInterior, filling_isClosedEmbedding.closure_image_eq,
    GenusTwoPreimages.diskInterior_dense, Set.image_univ]

/-- The intrinsic inside is precisely the ambient interior of the capped image. -/
theorem interior_capInclude_range :
    interior (Set.range capInclude) = capInclude '' OneHoledTorus.inside := by
  rw [capInclude_range_complement, interior_compl, closure_fillingInterior,
    filling_range, capInclude_inside_eq]
  ext y
  change (¬ radius y ≤ 1 / 2) ↔ 1 / 2 < radius y
  exact not_le

/-- An arbitrary self-homeomorphism sends intrinsic inside points to inside
points. Its local planar image is open in the capped surface. -/
theorem homeomorph_maps_inside
    (c2a : ClassicalInputs.JordanSchoenflies)
    (h : OneHoledTorus.Space ≃ₜ OneHoledTorus.Space)
    {x : OneHoledTorus.Space} (hx : x ∈ OneHoledTorus.inside) :
    h x ∈ OneHoledTorus.inside := by
  let := CappedTorusBridge.cappedCharts
  let x₀ : OneHoledTorus.inside := ⟨x, hx⟩
  let : Nonempty OneHoledTorus.inside := ⟨x₀⟩
  let b := insideInclude_isOpenEmbedding.toOpenPartialHomeomorph insideInclude
  let c := b.trans (chartAt ℂ (insideInclude x₀))
  have hxc : x₀ ∈ c.source := by
    change x₀ ∈ b.source ∩ b ⁻¹' (chartAt ℂ (insideInclude x₀)).source
    constructor
    · simp [b]
    · simp [b]
  let k := c.toHomeomorphSourceTarget
  let f : C(c.target, Space) :=
    ⟨fun z ↦ capInclude (h (k.symm z).1.1),
      capInclude_continuous.comp (h.continuous.comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp k.symm.continuous)))⟩
  have hfi : Function.Injective f := by
    intro z w he
    apply k.symm.injective
    apply Subtype.ext
    apply Subtype.ext
    exact h.injective (capInclude_injective he)
  have hfo : IsOpen (Set.range f) := by
    simpa only [Set.image_univ] using
      GenusTwoPreimages.surface_invariance_of_domain c2a c.open_target f hfi
        Set.univ isOpen_univ
  have hfr : Set.range f ⊆ Set.range capInclude := by
    rintro _ ⟨z, rfl⟩
    exact ⟨h (k.symm z).1.1, rfl⟩
  have hxf : capInclude (h x) ∈ Set.range f := by
    refine ⟨k ⟨x₀, hxc⟩, ?_⟩
    change capInclude (h (k.symm (k ⟨x₀, hxc⟩)).1.1) = capInclude (h x)
    rw [Homeomorph.symm_apply_apply]
  have hxi : capInclude (h x) ∈ interior (Set.range capInclude) :=
    (interior_maximal hfr hfo) hxf
  rw [interior_capInclude_range] at hxi
  obtain ⟨y, hy, he⟩ := hxi
  rwa [capInclude_injective he] at hy

/-- Both directions of a self-homeomorphism preserve the intrinsic inside. -/
theorem homeomorph_image_inside
    (c2a : ClassicalInputs.JordanSchoenflies)
    (h : OneHoledTorus.Space ≃ₜ OneHoledTorus.Space) :
    h '' OneHoledTorus.inside = OneHoledTorus.inside := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact homeomorph_maps_inside c2a h hx
  · intro hy
    exact ⟨h.symm y, homeomorph_maps_inside c2a h.symm hy, h.apply_symm_apply y⟩

/-- Boundary preservation has no independent classical input beyond the
Jordan--Schoenflies input already retained by the main theorem. -/
theorem boundaryPreservation_of_jordan
    (c2a : ClassicalInputs.JordanSchoenflies) : StandardSubsurfaceCurves.BoundaryPreservation := by
  intro h
  have hb : OneHoledTorus.boundary = OneHoledTorus.insideᶜ := by
    simp only [OneHoledTorus.inside, compl_compl]
  rw [hb, h.image_compl, homeomorph_image_inside c2a h]

end Topo.CappedBoundaryPreservation
