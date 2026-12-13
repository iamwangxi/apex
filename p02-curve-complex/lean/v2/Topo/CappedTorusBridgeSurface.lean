import Topo.CappedTorusInterior
import Topo.BranchedArcLiftDiskSeparation
import Mathlib.Topology.Covering.AddCircle

/-! The capped polygon is a charted closed surface.  In particular a
disk-bounding circle has disconnected complement. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open CappedTorusModel

@[instance_reducible] def circleCharts : ChartedSpace ℝ (AddCircle (1 : ℝ)) :=
  (AddCircle.isLocalHomeomorph_coe (1 : ℝ)).chartedSpace QuotientAddGroup.mk_surjective

@[instance_reducible] def planeCharts : ChartedSpace ℂ (ℝ × ℝ) :=
  Complex.equivRealProdCLM.toHomeomorph.chartedSpace

@[instance_reducible] def standardCharts : ChartedSpace ℂ StandardTorus := by
  letI := circleCharts
  letI : ChartedSpace ℂ (ModelProd ℝ ℝ) := planeCharts
  exact ChartedSpace.comp ℂ (ModelProd ℝ ℝ) StandardTorus

@[instance_reducible] def cappedCharts : ChartedSpace ℂ CappedPolygon.Space := by
  letI := standardCharts
  exact CappedPolygon.standardHomeomorph.symm.chartedSpace

theorem capped_boundsDisk_separates
    (hJ : GenusTwoSphereClassical.Jordan) {Z : Set CappedPolygon.Space}
    (h : SurfaceCurves.BoundsDisk Z) : SurfaceCurves.Separates Z := by
  letI := cappedCharts
  exact GenusTwoPreimages.bounds_disk_separates hJ h

end Topo.CappedTorusBridge
