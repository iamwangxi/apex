import Topo.LoopCrossingPushNormalize
import Topo.LoopCrossingPushChart

/-! The loop disk-side push, with an actual transverse representative and
an embedding of its physical beta crossings into the retained points. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.LoopCrossingPush
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HatcherSurgery

theorem exists_guarded_boundary_graph {E : Set Space} (P : DiskPatch E)
    (a : ProperArc) (hfront : a.carrier ⊆ frontier E)
    (β : Arc) {S K U : Set Space} (hS : IsClosed S) (hmS : marks ⊆ S)
    (haS : Disjoint (a.carrier \ marks) S)
    (hres : (a.carrier \ marks) ∩ closure (β.interior ∩ interior E) ⊆ K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ Q : BoundaryGraphPush P a S, Q.arc.toArc.interior ∩ β.interior ⊆ U := by
  let S' := S ∪ (closure (β.interior ∩ interior E) ∩ Uᶜ)
  have hS' : IsClosed S' := hS.union (isClosed_closure.inter hU.isClosed_compl)
  have hmS' : marks ⊆ S' := hmS.trans Set.subset_union_left
  have haS' : Disjoint (a.carrier \ marks) S' := by
    apply Set.disjoint_left.mpr
    intro x hx hxS
    rcases hxS with hxS | ⟨hxc, hxn⟩
    · exact Set.disjoint_left.mp haS hx hxS
    · exact hxn (hKU (hres ⟨hx, hxc⟩))
  obtain ⟨Q⟩ := exists_boundaryGraphPush P a hfront hS' hmS' haS'
  let R : BoundaryGraphPush P a S := {
    Q with avoids := Q.avoids.mono_right Set.subset_union_left }
  refine ⟨R, ?_⟩
  rintro x ⟨hxb, hxβ⟩
  by_contra hxU
  exact Set.disjoint_left.mp Q.avoids hxb
    (Or.inr ⟨subset_closure ⟨hxβ, Q.inside hxb⟩, hxU⟩)

theorem loop_push_data (hJ : JordanSchoenflies) (hS : ProperDiskArcSchoenflies)
    (hA : DiskAlexander) {β : Arc} {w : SegmentWitness β.1} {a : ProperArc}
    (D : CutData w a) (hf : FiniteCrossings a.toArc β)
    {E : Set Space} (P : DiskPatch E) (hE : frontier E = D.raw.carrier)
    (hfree : Disjoint a.toArc.interior (interior E))
    {S : Set Space} (hclosed : IsClosed S) (hmarks : marks ⊆ S)
    (hraw : Disjoint (D.raw.carrier \ marks) S) :
    Nonempty (SurgerySpecifications.PushData D E S) := by
  classical
  obtain ⟨PN, angle, U, hU, hcontains, hboundary, hβ⟩ :=
    exists_normalized_retained_germs hJ hS hA D hf P hE
  let O := ⋃ i : D.retained, U i
  have hO : IsOpen O := isOpen_iUnion hU
  have hcover : D.retained ⊆ O := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hcontains ⟨x, hx⟩⟩
  obtain ⟨Q, hQO⟩ := exists_guarded_boundary_graph PN D.raw (by rw [hE]) β
    hclosed hmarks hraw (HalfWindow.residual_supported_retained hJ D hf P hE hfree)
    hO hcover
  have hfibers : Q.arc.toArc.interior ∩ β.interior ⊆
      ⋃ i : D.retained, Set.range (HalfWindow.radialFiber PN (angle i)) := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hQO hx)
    have hxU : x ∈ U i ∩ interior E := ⟨hi, Q.inside hx.1⟩
    exact Set.mem_iUnion.mpr ⟨i, ((Set.ext_iff.mp (hβ i) x).mp ⟨hx.2.1, hxU⟩).1⟩
  obtain ⟨pairing⟩ := Q.crossing_pairing angle hfibers
  have hfinite := Q.crossings_finite (D.retained_finite hf) angle hfibers
  have htransverse : FiniteCrossings Q.arc.toArc β := by
    refine ⟨hfinite, ?_⟩
    intro x hx
    obtain ⟨s, hs⟩ := hx.1.1
    have hs0 : s ≠ 0 := by
      intro he
      exact hx.1.2 (by rw [← hs, he, Q.arc.start]; exact Set.mem_range_self _)
    have hs1 : s ≠ 1 := by
      intro he
      exact hx.1.2 (by rw [← hs, he, Q.arc.finish]; exact Set.mem_range_self _)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hQO hx)
    have hxU : x ∈ U i ∩ interior E := ⟨hi, Q.inside hx.1⟩
    obtain ⟨t, ht⟩ := ((Set.ext_iff.mp (hβ i) x).mp ⟨hx.2.1, hxU⟩).1
    have hangle : Q.angle s = angle i := Q.graph_angle (hs.trans ht.symm)
    rw [← hs]
    apply Q.crossesAt_of_radial_germ hs0 hs1 ((hU i).inter isOpen_interior) (hs ▸ hxU)
    rw [hangle]
    exact hβ i
  exact ⟨{
    arc := Q.arc
    homotopy := Q.homotopy
    inside := Q.inside
    avoids := Q.avoids
    transverse := htransverse
    pairing := pairing }⟩

end Topo.MarkedSphere.LoopCrossingPush

namespace Topo.MarkedSphere.SurgerySpecifications
open ClassicalInputs Topo.PLBigonSurgery

theorem loopcrossingpush_proved (hJ : JordanSchoenflies)
    (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander) : LoopCrossingPush := by
  intro β w a D hf _he _hloop E P hE hfree S hclosed hmarks hraw
  exact LoopCrossingPush.loop_push_data hJ hS hA D hf P hE hfree hclosed hmarks hraw

end Topo.MarkedSphere.SurgerySpecifications
