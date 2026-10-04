import Topo.ArcSurgeryHalfWindow
import Topo.SurgerySpecifications

/-! Radial graph data and physical crossing labels for the loop task. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.LoopCrossingPush
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HatcherSurgery

theorem radialPoint_angle {z v : Circle} {d e : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (he0 : 0 ≤ e) (he1 : e < 1)
    (h : radialPoint z d hd0 hd1 = radialPoint v e he0 he1) : z = v := by
  have hn := congrArg (fun p : GenusTwo.Disk ↦ ‖p.1‖) h
  rw [radialPoint_norm, radialPoint_norm] at hn
  have hde : d = e := by linarith
  have hc := congrArg Subtype.val h
  change ((1 - d : ℝ) : ℂ) * (z : ℂ) = ((1 - e : ℝ) : ℂ) * (v : ℂ) at hc
  rw [hde] at hc
  have hp : ((1 - e : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr he1).ne'
  exact Subtype.ext (mul_left_cancel₀ hp hc)

theorem radialPoint_fiber_angle {z v : Circle} {d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d < 1) (t : unitInterval)
    (h : radialPoint z d hd0 hd1 = HalfWindow.fiberDisk v t) : z = v := by
  have hn := congrArg (fun p : GenusTwo.Disk ↦ ‖p.1‖) h
  rw [radialPoint_norm, HalfWindow.fiberDisk_norm] at hn
  have ht : (t : ℝ) = d := by linarith
  have hte : HalfWindow.fiberDisk v t = radialPoint v d hd0 hd1 := by
    apply Subtype.ext
    change ((1 - (t : ℝ) : ℝ) : ℂ) * (v : ℂ) = ((1 - d : ℝ) : ℂ) * (v : ℂ)
    rw [ht]
  exact radialPoint_angle hd0 hd1 hd0 hd1 (h.trans hte)

/-- The graph is exhibited, including its proper homotopy and obstacle control. -/
structure BoundaryGraphPush {E : Set Space} (P : DiskPatch E)
    (a : ProperArc) (S : Set Space) where
  arc : ProperArc
  homotopy : ProperHomotopy a arc
  inside : arc.toArc.interior ⊆ interior E
  avoids : Disjoint arc.toArc.interior S
  angle : C(unitInterval, Circle)
  angle_simple : ∀ s t, angle s = angle t →
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)
  boundary : ∀ s, (DiskArc.Patch.patchCoordinates P).map
    (GenusTwo.boundaryPoint (angle s)) = a.param s
  depth : C(unitInterval, ℝ)
  depth_nonneg : ∀ s, 0 ≤ depth s
  depth_lt_one : ∀ s, depth s < 1
  depth_le_half : ∀ s, depth s ≤ 1 / 2
  depth_pos : ∀ s, s ≠ 0 → s ≠ 1 → 0 < depth s
  graph : ∀ s, arc.param s = (DiskArc.Patch.patchCoordinates P).map
    (radialPoint (angle s) (depth s) (depth_nonneg s) (depth_lt_one s))

namespace BoundaryGraphPush
variable {E S : Set Space} {P : DiskPatch E} {a : ProperArc}
    (Q : BoundaryGraphPush P a S)

theorem graph_angle {s : unitInterval} {z : Circle} {t : unitInterval}
    (h : Q.arc.param s = HalfWindow.radialFiber P z t) : Q.angle s = z := by
  rw [Q.graph] at h
  exact radialPoint_fiber_angle (Q.depth_nonneg s) (Q.depth_lt_one s) t
    ((DiskArc.Patch.patchCoordinates P).injective h)

theorem one_per_fiber (z : Circle) {x y : Space}
    (hx : x ∈ Q.arc.toArc.interior ∩ Set.range (HalfWindow.radialFiber P z))
    (hy : y ∈ Q.arc.toArc.interior ∩ Set.range (HalfWindow.radialFiber P z)) : x = y := by
  obtain ⟨⟨⟨s, hs⟩, hxm⟩, t, ht⟩ := hx
  obtain ⟨⟨⟨u, hu⟩, hym⟩, v, hv⟩ := hy
  have hsu : Q.angle s = Q.angle u :=
    (Q.graph_angle (hs.trans ht.symm)).trans (Q.graph_angle (hu.trans hv.symm)).symm
  rcases Q.angle_simple s u hsu with he | he | he
  · exact hs.symm.trans (he ▸ hu)
  · exact False.elim (hxm (by rw [← hs, he.1, Q.arc.start]; exact Set.mem_range_self _))
  · exact False.elim (hxm (by rw [← hs, he.1, Q.arc.finish]; exact Set.mem_range_self _))

theorem crossing_pairing {β : Arc} {points : Set Space}
    (angle : points → Circle)
    (hcover : Q.arc.toArc.interior ∩ β.interior ⊆
      ⋃ i : points, Set.range (HalfWindow.radialFiber P (angle i))) :
    Nonempty ({x : Space // x ∈ Q.arc.toArc.interior ∩ β.interior} ↪ points) := by
  classical
  have hex : ∀ x : {x : Space // x ∈ Q.arc.toArc.interior ∩ β.interior},
      ∃ i : points, x.1 ∈ Set.range (HalfWindow.radialFiber P (angle i)) := by
    intro x
    exact Set.mem_iUnion.mp (hcover x.2)
  choose label hlabel using hex
  refine ⟨⟨label, ?_⟩⟩
  intro x y he
  apply Subtype.ext
  exact Q.one_per_fiber (angle (label x)) ⟨x.2.1, hlabel x⟩
    ⟨y.2.1, he ▸ hlabel y⟩

theorem crossings_finite {β : Arc} {points : Set Space} (hfin : points.Finite)
    (angle : points → Circle)
    (hcover : Q.arc.toArc.interior ∩ β.interior ⊆
      ⋃ i : points, Set.range (HalfWindow.radialFiber P (angle i))) :
    (Q.arc.toArc.interior ∩ β.interior).Finite := by
  obtain ⟨e⟩ := Q.crossing_pairing angle hcover
  let := hfin.to_subtype
  let := Finite.of_injective e e.injective
  exact Set.toFinite _

end BoundaryGraphPush
end Topo.MarkedSphere.LoopCrossingPush
