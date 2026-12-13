import Topo.ArcSurgeryConnectionCount

/-! The exact interface for a local crossing window. Its source intersection
and boundary locations are project obligations, not an assumed supplier. The
crossing number and transverse chart are derived from the constructed bridge. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Connection
open ClassicalInputs Topo.PLBigonSurgery

structure CrossingWindow (source axis β : Arc) (E O : Set Space) (p q : Space) where
  replacement : PatchReplacement source
  bridge : ChartedBridge axis β E O p q
  target_exact : replacement.targetCarrier = Set.range bridge.curve
  target_interior : ∀ s, s ≠ 0 → s ≠ 1 → bridge.curve s ∈ interior replacement.disk

def crossingWindow_of_curves {source axis β : Arc} {E O D : Set Space}
    (P : DiskPatch D) (hDm : Disjoint D marks)
    (g : C(unitInterval, Space)) (hgi : Function.Injective g)
    (hgexact : Set.range g = source.1 ∩ D)
    (hg0 : g 0 ∈ frontier D) (hg1 : g 1 ∈ frontier D)
    (hgint : ∀ s, s ≠ 0 → s ≠ 1 → g s ∈ interior D)
    {p q : Space} (B : ChartedBridge axis β E O p q)
    (hBD : Set.range B.curve ⊆ D) (hB0 : B.curve 0 = g 0) (hB1 : B.curve 1 = g 1)
    (hBint : ∀ s, s ≠ 0 → s ≠ 1 → B.curve s ∈ interior D) :
    CrossingWindow source axis β E O p q := by
  have hgD : Set.range g ⊆ D := by rw [hgexact]; exact Set.inter_subset_right
  let f := properDiskArc_of_curve P g hgi hgD hg0 hg1 hgint
  let t := properDiskArc_of_curve P B.curve B.injective hBD (hB0 ▸ hg0) (hB1 ▸ hg1) hBint
  have htExact := properDiskArc_of_curve_exact P B.curve B.injective hBD
    (hB0 ▸ hg0) (hB1 ▸ hg1) hBint
  let R : PatchReplacement source := {
    disk := D
    patch := P
    no_marks := hDm
    source := f
    target := t
    source_exact := (properDiskArc_of_curve_exact P g hgi hgD hg0 hg1 hgint).trans hgexact
    same_start := by
      change P.chart.symm ⟨g 0, hgD (Set.mem_range_self 0)⟩ =
        P.chart.symm ⟨B.curve 0, hBD (Set.mem_range_self 0)⟩
      exact congrArg P.chart.symm (Subtype.ext hB0.symm)
    same_finish := by
      change P.chart.symm ⟨g 1, hgD (Set.mem_range_self 1)⟩ =
        P.chart.symm ⟨B.curve 1, hBD (Set.mem_range_self 1)⟩
      exact congrArg P.chart.symm (Subtype.ext hB1.symm) }
  exact ⟨R, B, htExact, hBint⟩

namespace CrossingWindow
variable {source axis β : Arc} {E O : Set Space} {p q : Space}
  (W : CrossingWindow source axis β E O p q)

theorem target_crossings_exact :
    (W.replacement.targetCarrier \ marks) ∩ β.interior = {W.bridge.newPoint} := by
  rw [W.target_exact, ← W.bridge.crossing_exact]
  ext x
  constructor
  · rintro ⟨⟨hx, _⟩, hb⟩
    exact ⟨hx, hb⟩
  · rintro ⟨hx, hb⟩
    exact ⟨⟨hx, hb.2⟩, hb⟩

theorem crossing_inside_window : W.bridge.newPoint ∈ interior W.replacement.disk := by
  have hx : W.bridge.newPoint ∈ Set.range W.bridge.curve ∩ β.interior :=
    W.bridge.crossing_exact.symm ▸ Set.mem_singleton _
  obtain ⟨s, hs⟩ := hx.1
  have hs0 : s ≠ 0 := by
    intro he
    exact W.bridge.start_misses_beta (he ▸ hs.symm ▸ hx.2.1)
  have hs1 : s ≠ 1 := by
    intro he
    exact W.bridge.finish_misses_beta (he ▸ hs.symm ▸ hx.2.1)
  exact hs ▸ W.target_interior s hs0 hs1

theorem target_chart :
    ∃ C : CarrierCrossingChart W.replacement.targetCarrier β.1 W.bridge.newPoint,
      Set.range C.map ⊆ interior W.replacement.disk := by
  rw [W.target_exact]
  exact W.bridge.crossing_chart (interior W.replacement.disk) isOpen_interior W.crossing_inside_window

theorem target_inside_side : W.replacement.targetCarrier ⊆ interior E :=
  W.target_exact.symm ▸ W.bridge.inside_side

theorem target_misses_axis : Disjoint W.replacement.targetCarrier axis.1 :=
  W.target_exact.symm ▸ W.bridge.misses_old

end CrossingWindow

structure AvoidingWindow (source β : Arc) where
  replacement : PatchReplacement source
  target_avoids_beta : Disjoint replacement.targetCarrier β.1

theorem AvoidingWindow.target_crossings_empty {source β : Arc} (W : AvoidingWindow source β) :
    (W.replacement.targetCarrier \ marks) ∩ β.interior = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, hb⟩
  exact Set.disjoint_left.mp W.target_avoids_beta hx.1 hb.1

end Topo.MarkedSphere.HatcherSurgery.Connection
