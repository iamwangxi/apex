import Topo.HatcherSurgeryLocalElbow

/-! The completed first-cut stage for every positive finite map. The output
is an essential raw branch, not a supplied Hatcher push-off or surgery step. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition Complex.FiniteSurgeryChain
local instance (priority := 10000) : DecidableEq Vertex := Classical.decEq Vertex

structure EssentialCut {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {β : EssentialArc} {s : Finset Vertex} {J : JointMinimalFamily ht hg β s}
    {w : SegmentWitness β.1.1} (H : FirstHit J w) where
  oldParam : ProperArc
  old_carrier : oldParam.carrier = (J.rep H.selected).1.1
  data : CutData w oldParam
  same_time : data.time = H.time
  essential : Essential data.raw.carrier

theorem exists_essentialCut {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {β : EssentialArc} {s : Finset Vertex} {J : JointMinimalFamily ht hg β s}
    {w : SegmentWitness β.1.1} (c2b : ArcNonseparation) (cl : BasedLoopIsotopySplit)
    (H : FirstHit J w) : Nonempty (EssentialCut H) := by
  obtain ⟨a, ha⟩ := exists_proper_of_arc (J.rep H.selected).1
  obtain ⟨D, hD⟩ := H.exists_cutData a ha
  have he : Essential a.carrier := ha.symm ▸ (J.rep H.selected).2
  rcases D.has_essential_branch he c2b cl with hb | hb
  · exact ⟨⟨a, ha, D, hD, hb⟩⟩
  · exact ⟨⟨a.reverse, a.reverse_carrier.trans ha, D.reverse, hD, hb⟩⟩

def EssentialCut.arc {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {β : EssentialArc} {s : Finset Vertex} {J : JointMinimalFamily ht hg β s}
    {w : SegmentWitness β.1.1} {H : FirstHit J w} (C : EssentialCut H) : EssentialArc :=
  ⟨C.data.raw.toArc, C.essential⟩

structure FiniteFirstCut (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) (F : Complex Vertex) (hF : F.faces.Finite) (f : VertexMap F A)
    (w : SegmentWitness β.1.1) where
  family : JointMinimalFamily ht hg β (finiteVertexImage F hF f)
  firstHit : FirstHit family w
  source : Vertex
  source_used : source ∈ finiteLabels F hF
  source_image : f.toFun source = firstHit.selected
  cut : EssentialCut firstHit

/-- All end configurations are covered, without a push-off existence input. -/
theorem exists_finiteFirstCut (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hm : FiniteSimultaneousMinimalPosition) (c2b : ArcNonseparation)
    (β : EssentialArc) (w : SegmentWitness β.1.1)
    (F : Complex Vertex) (hF : F.faces.Finite) (f : VertexMap F A)
    (hp : 0 < finiteComplexity ht hg β F hF f) :
    Nonempty (FiniteFirstCut ht hg β F hF f w) := by
  obtain ⟨J⟩ := finite_map_joint_minimal ht hg ci cl hm β F hF f
  obtain ⟨H⟩ := exists_firstHit J w (crossing_union_nonempty_of_positive J hp)
  obtain ⟨u, hu, huf⟩ := H.selected_used
  obtain ⟨C⟩ := exists_essentialCut c2b cl H
  exact ⟨⟨J, H, u, hu, huf, C⟩⟩

namespace FiniteFirstCut
variable {ht : RelativeTameness} {hg : GraphGeneralPosition}
  {β : EssentialArc} {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}
  {w : SegmentWitness β.1.1} (P : FiniteFirstCut ht hg β F hF f w)

theorem spectators_safe {v : Vertex} (hv : v ∈ relevantLabels F hF f P.source) :
    Disjoint P.cut.arc.1.interior (P.family.rep v).1.interior := by
  have hv' := Finset.mem_erase.mp hv
  have he := affected_edge hv'.2
  rw [P.source_image] at he
  exact P.firstHit.raw_spectator_safe P.cut.oldParam P.cut.old_carrier P.cut.data
    P.cut.same_time (affected_subset_image hv'.2)
    (fun hn ↦ hv'.1 (hn.symm.trans P.source_image.symm)) he

theorem old_transverse : FiniteCrossings P.cut.oldParam.toArc β.1 := by
  have he : P.cut.oldParam.toArc = (P.family.rep P.firstHit.selected).1 :=
    Subtype.ext P.cut.old_carrier
  rw [he]
  exact P.family.transverse_base P.firstHit.selected_mem P.firstHit.selected_ne_base

theorem retained_strict_bound : P.cut.data.retained.ncard <
    crossingRank ht hg β (f.toFun P.source) := by
  have hlt := P.cut.data.retained_card_lt P.old_transverse
  have he : P.cut.oldParam.toArc = (P.family.rep P.firstHit.selected).1 :=
    Subtype.ext P.cut.old_carrier
  rw [he, P.family.minimal _ P.firstHit.selected_mem P.firstHit.selected_ne_base,
    ← P.source_image] at hlt
  exact hlt

theorem raw_not_transverse : ¬ FiniteCrossings P.cut.arc.1 β.1 :=
  P.cut.data.raw_not_finiteCrossings

end FiniteFirstCut
end Topo.MarkedSphere.HatcherSurgery
