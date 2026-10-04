import Topo.LiftForwardAdjacencyConeAtlas
import Topo.BranchRadialNormalizationBranchNormalization

/-! H strengthened by compatibility with six fixed octahedral cone coordinates.
Only the projection and its local coordinates occur in the specification.
Agreement is required on a positive open coordinate ball, so charts can shrink.
No orientation of the target or source is prescribed. -/
noncomputable section
open Set Topology
namespace Topo.GenusTwoCoverInputs
open GenusTwo LiftForwardAdjacency

/-- Paired square coordinates for the SAME projection, agreeing with the
preselected lower cone coordinates near the labelled branch value. -/
structure CompatibleSquare (C : Cover) (k : MarkedSphere.Mark) where
  point : Space
  projects_to : C.p point = MarkedSphere.mark k
  chart : BranchChart C.p point (MarkedSphere.mark k)
  radius : ℝ
  radius_pos : 0 < radius
  agrees : ∀ z : ℂ, ‖z‖ < radius → chart.downMap z = coneAt k z

/-- Independent coordinate data for all six labelled branch values. -/
def Cover.ConeCompatible (C : Cover) : Prop :=
  ∀ k : MarkedSphere.Mark, Nonempty (CompatibleSquare C k)

/-- H_cone: H plus prescribed local square-coordinate compatibility.
This proposition is an explicit classical parameter, not a new axiom. -/
def ConeCompatibleCoverExists : Prop := ∃ C : Cover, C.ConeCompatible

theorem ConeCompatibleCoverExists.forget (h : ConeCompatibleCoverExists) : CoverExists :=
  ⟨h.choose⟩

namespace CompatibleSquare

def shrink {C : Cover} {k : MarkedSphere.Mark} (D : CompatibleSquare C k)
    (r : ℝ) (hr : 0 < r) (hle : r ≤ D.radius) : CompatibleSquare C k :=
  { point := D.point
    projects_to := D.projects_to
    chart := D.chart
    radius := r
    radius_pos := hr
    agrees := fun z hz ↦ D.agrees z (hz.trans_le hle) }

/-- The actual square formula in the specified lower coordinates. -/
theorem square_in_cone {C : Cover} {k : MarkedSphere.Mark} (D : CompatibleSquare C k)
    (z : ℂ) (hz : ‖z‖ ^ 2 < D.radius) :
    C.p (D.chart.upMap z) = coneAt k (z ^ 2) := by
  rw [D.chart.square_upMap, D.agrees _ (by simpa only [norm_pow] using hz)]

theorem carrier_eq_cone {C : Cover} {k : MarkedSphere.Mark} (D : CompatibleSquare C k)
    {R : ℝ} (hR : R < D.radius) :
    BranchRadialNormalization.carrier D.chart.downMap R = BranchRadialNormalization.carrier (coneAt k) R := by
  simp only [BranchRadialNormalization.carrier_eq]
  apply Set.image_congr
  intro z hz
  have hzr : ‖z‖ ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  exact D.agrees z (hzr.trans_lt hR)

theorem graph_eq_cone {C : Cover} {k : MarkedSphere.Mark} (D : CompatibleSquare C k)
    {R : ℝ} (hR : R < D.radius) (f : ℝ → ℝ) :
    D.chart.downMap '' BranchRadialNormalization.graph f R = coneAt k '' BranchRadialNormalization.graph f R := by
  apply Set.image_congr
  intro z hz
  exact D.agrees z ((BranchRadialNormalization.graph_norm hz).trans_lt hR)

end CompatibleSquare
end Topo.GenusTwoCoverInputs
