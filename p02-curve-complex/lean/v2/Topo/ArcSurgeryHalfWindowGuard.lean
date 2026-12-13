import Topo.ArcSurgeryHalfWindowZero
import Topo.ArcSurgeryHalfWindowFamily

/-! The cut point is removed from the exceptional support of the loop push. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition FiniteSurgeryChain Complex.FiniteSurgeryChain
local instance (priority := 10000) : DecidableEq Vertex := Classical.decEq Vertex

theorem residual_supported_retained (hJ : JordanSchoenflies) {β : Arc}
    {w : SegmentWitness β.1} {a : ProperArc} (D : HatcherSurgery.CutData w a)
    (hf : FiniteCrossings a.toArc β) {E : Set Space} (P : DiskPatch E)
    (hE : frontier E = D.raw.carrier) (hfree : Disjoint a.toArc.interior (interior E)) :
    (D.raw.carrier \ marks) ∩ closure (β.interior ∩ interior E) ⊆ D.retained := by
  intro x hx
  rcases D.residual_supported (β := β) hE hx with hr | he
  · exact hr
  · have heq : x = w.param D.time := Set.mem_singleton_iff.mp he
    exact False.elim (cut_not_residual hJ D hf P hE hfree (heq ▸ hx.2))

theorem exists_loop_source_retained_guard {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {β : EssentialArc} {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}
    {w : SegmentWitness β.1.1} (P : HatcherSurgery.FiniteFirstCut ht hg β F hF f w)
    (hJ : JordanSchoenflies) (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hloop : P.cut.data.raw.first = P.cut.data.raw.last)
    {U : Set Space} (hU : IsOpen U) (hcover : P.cut.data.retained (β := β.1) ⊆ U) :
    ∃ E : Set Space, ∃ PE : DiskPatch E, ∃ b : EssentialArc,
      frontier E = P.cut.data.raw.carrier ∧ classOf b = classOf P.cut.arc ∧
      b.1.interior ⊆ interior E ∧ b.1.interior ∩ β.1.interior ⊆ U ∧
      ∀ v ∈ affectedLabels F hF f P.source,
        Disjoint b.1.interior (P.family.rep v).1.interior := by
  obtain ⟨E, ⟨PE⟩, hE, hfree⟩ := P.cut.data.exists_old_free_disk_side hJ hloop
  have hparam : P.cut.oldParam.toArc = (P.family.rep P.firstHit.selected).1 :=
    Subtype.ext P.cut.old_carrier
  have hf : FiniteCrossings P.cut.oldParam.toArc β.1 := by
    rw [hparam]
    exact P.family.transverse_base P.firstHit.selected_mem P.firstHit.selected_ne_base
  let S := relevantCarrier P.family P.source ∪ marks
  have hS : IsClosed S := (relevantCarrier_closed P.family P.source).union marks_finite.isClosed
  have hmS : marks ⊆ S := Set.subset_union_right
  have hrawS : Disjoint (P.cut.data.raw.carrier \ marks) S := by
    apply Set.disjoint_left.mpr
    intro x hx hs
    rcases hs with hs | hs
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hs
      exact Set.disjoint_left.mp (P.spectators_safe v.2) hx ⟨hv, hx.2⟩
    · exact hx.2 hs
  obtain ⟨b, hb, hbi, hbS, hbU⟩ := Connection.guarded_boundary_push PE P.cut.data.raw
    (by rw [hE]) P.cut.essential ci cl β.1 hS hmS hrawS
    (residual_supported_retained hJ P.cut.data hf PE hE hfree) hU hcover
  refine ⟨E, PE, b, hE, hb, hbi, hbU, ?_⟩
  intro v hv
  by_cases he : v = f.toFun P.source
  · rw [he, P.source_image, ← hparam]
    exact hfree.symm.mono_left hbi
  · have hvrel : v ∈ relevantLabels F hF f P.source := Finset.mem_erase.mpr ⟨he, hv⟩
    apply hbS.mono_right
    intro x hx
    exact Or.inl (Set.mem_iUnion.mpr ⟨⟨v, hvrel⟩, hx.1⟩)

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
