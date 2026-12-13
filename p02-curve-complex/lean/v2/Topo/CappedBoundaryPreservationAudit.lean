import Topo.CappedBoundaryPreservation

/-! Reproducible type and kernel-dependency audit for boundary preservation. -/
set_option pp.fullNames true
set_option pp.proofs false

#print Topo.StandardSubsurfaceCurves.BoundaryPreservation
#print Topo.CappedBoundaryPreservation.closure_fillingInterior
#print Topo.CappedBoundaryPreservation.interior_capInclude_range
#print Topo.CappedBoundaryPreservation.homeomorph_maps_inside
#print Topo.CappedBoundaryPreservation.homeomorph_image_inside
#print Topo.CappedBoundaryPreservation.boundaryPreservation_of_jordan

#print axioms Topo.CappedBoundaryPreservation.closure_fillingInterior
#print axioms Topo.CappedBoundaryPreservation.interior_capInclude_range
#print axioms Topo.CappedBoundaryPreservation.homeomorph_maps_inside
#print axioms Topo.CappedBoundaryPreservation.homeomorph_image_inside
#print axioms Topo.CappedBoundaryPreservation.boundaryPreservation_of_jordan

-- Check both the named original proposition and its literal expansion.
#check (Topo.CappedBoundaryPreservation.boundaryPreservation_of_jordan :
  Topo.ClassicalInputs.JordanSchoenflies → Topo.StandardSubsurfaceCurves.BoundaryPreservation)

#check (Topo.CappedBoundaryPreservation.boundaryPreservation_of_jordan :
  Topo.ClassicalInputs.JordanSchoenflies →
    ∀ h : Topo.OneHoledTorus.Space ≃ₜ Topo.OneHoledTorus.Space,
      h '' Topo.OneHoledTorus.boundary = Topo.OneHoledTorus.boundary)
