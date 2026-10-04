import Topo.DiskAlexanderScaling

/-! Type and kernel-dependency audit of the Alexander scaling construction. -/

#check Topo.DiskAlexanderScaling.diskAlexander
#print Topo.PLBigonSurgery.DiskAlexander

open Topo.MarkedSphere Topo.ClassicalInputs in
#check (show (∀ h : ClosedDisc ≃ₜ ClosedDisc,
  (∀ z ∈ discBoundary, h z = z) →
  ∃ H : Topo.AmbientIsotopy discBoundary, H.slice 1 = h)
  from Topo.DiskAlexanderScaling.diskAlexander)

#check @Topo.DiskAlexanderScaling.planeExtension
#print axioms Topo.DiskAlexanderScaling.planeExtension

#check @Topo.DiskAlexanderScaling.planeExtension_inside
#print axioms Topo.DiskAlexanderScaling.planeExtension_inside

#check @Topo.DiskAlexanderScaling.planeExtension_fixed
#print axioms Topo.DiskAlexanderScaling.planeExtension_fixed

#check @Topo.DiskAlexanderScaling.norm_image_le
#print axioms Topo.DiskAlexanderScaling.norm_image_le

#check @Topo.DiskAlexanderScaling.mem_ball_iff
#print axioms Topo.DiskAlexanderScaling.mem_ball_iff

#check @Topo.DiskAlexanderScaling.scaledHomeomorph
#print axioms Topo.DiskAlexanderScaling.scaledHomeomorph

#check @Topo.DiskAlexanderScaling.scaled_apply
#print axioms Topo.DiskAlexanderScaling.scaled_apply

#check @Topo.DiskAlexanderScaling.scaled_zero
#print axioms Topo.DiskAlexanderScaling.scaled_zero

#check @Topo.DiskAlexanderScaling.scaled_fixed
#print axioms Topo.DiskAlexanderScaling.scaled_fixed

#check @Topo.DiskAlexanderScaling.scaled_norm_le
#print axioms Topo.DiskAlexanderScaling.scaled_norm_le

#check @Topo.DiskAlexanderScaling.scaled_displacement
#print axioms Topo.DiskAlexanderScaling.scaled_displacement

#check @Topo.DiskAlexanderScaling.continuous_scaled
#print axioms Topo.DiskAlexanderScaling.continuous_scaled

#check @Topo.DiskAlexanderScaling.discSlice
#print axioms Topo.DiskAlexanderScaling.discSlice

#check @Topo.DiskAlexanderScaling.discSlice_apply
#print axioms Topo.DiskAlexanderScaling.discSlice_apply

#check @Topo.DiskAlexanderScaling.discIsotopy
#print axioms Topo.DiskAlexanderScaling.discIsotopy

#check @Topo.DiskAlexanderScaling.diskAlexander
#print axioms Topo.DiskAlexanderScaling.diskAlexander

