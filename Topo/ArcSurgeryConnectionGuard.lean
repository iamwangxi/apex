import Topo.ArcSurgeryConnectionCount

/-! The loop-side outside-window guard is derived from the first-cut data,
not assumed as a Hatcher input. Crossings within the windows are not asserted
finite until exhibited proper replacements have been realized. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery.Connection
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition Topo.PLBigonSurgery Complex.FiniteSurgeryChain
local instance (priority := 10000) : DecidableEq Vertex := Classical.decEq Vertex

theorem initial_segment_misses_residual {β : Arc} (w : SegmentWitness β.1)
    {E : Set Space} {τ t : unitInterval} (ht : t < τ)
    (hfront : ∀ u, u ≤ τ → w.param u ∈ frontier E) :
    w.param t ∉ closure (β.interior ∩ interior E) := by
  obtain ⟨r, htr, hrτ⟩ := exists_between ht
  let T : Set Space := w.param '' Set.Icc r 1
  have hTc : IsClosed T := ((isClosed_Icc : IsClosed (Set.Icc r (1 : unitInterval))).isCompact.image
    w.continuous).isClosed
  have hsub : β.interior ∩ interior E ⊆ T := by
    rintro x ⟨hxβ, hxE⟩
    obtain ⟨u, hu⟩ := w.image.symm ▸ hxβ.1
    by_cases hru : r ≤ u
    · exact ⟨u, ⟨hru, u.2.2⟩, hu⟩
    · exfalso
      have huf : w.param u ∈ frontier E := hfront u ((not_le.mp hru).trans hrτ).le
      exact huf.2 (hu.symm ▸ hxE)
  have hcl : closure (β.interior ∩ interior E) ⊆ T := closure_minimal hsub hTc
  intro hx
  obtain ⟨u, hu, hut⟩ := hcl hx
  have he := w.injective hut
  rw [he] at hu
  exact htr.not_ge hu.1

namespace CutData
variable {β : Arc} {w : SegmentWitness β.1} {a : ProperArc} (D : HatcherSurgery.CutData w a)

def _root_.Topo.MarkedSphere.HatcherSurgery.CutData.exceptional : Set Space := D.retained (β := β) ∪ {w.param D.time}

theorem _root_.Topo.MarkedSphere.HatcherSurgery.CutData.exceptional_finite (hf : FiniteCrossings a.toArc β) : D.exceptional.Finite :=
  (D.retained_finite (β := β) hf).union (Set.finite_singleton _)

theorem _root_.Topo.MarkedSphere.HatcherSurgery.CutData.stem_on_frontier_of_subset {E : Set Space}
    (hE : D.raw.carrier ⊆ frontier E) (u : unitInterval) (hu : u ≤ D.time) :
    w.param u ∈ frontier E := by
  apply hE
  rw [D.raw_carrier]
  obtain ⟨s, hs⟩ := affI_surj D.time_pos ⟨u.2.1, hu⟩
  exact Or.inl ⟨s, by change w.param (affI 0 D.time s) = w.param u; rw [hs]⟩

theorem _root_.Topo.MarkedSphere.HatcherSurgery.CutData.residual_supported_of_subset {E : Set Space}
    (hE : D.raw.carrier ⊆ frontier E) :
    (D.raw.carrier \ marks) ∩ closure (β.interior ∩ interior E) ⊆ D.exceptional := by
  have hfront := D.stem_on_frontier_of_subset (β := β) hE
  have hβcl : closure (β.interior ∩ interior E) ⊆ β.1 := closure_minimal
    (fun _ hx ↦ hx.1.1) (arc_carrier_closed β)
  rintro x ⟨⟨hx, hxm⟩, hxcl⟩
  rw [D.raw_carrier] at hx
  rcases hx with ⟨s, rfl⟩ | hx
  · have hu := (affI_mem_Icc D.time_pos.le s).2
    by_cases he : affI 0 D.time s = D.time
    · exact Or.inr (Set.mem_singleton_iff.mpr (by change w.param (affI 0 D.time s) = _; rw [he]))
    · exact False.elim (initial_segment_misses_residual w (lt_of_le_of_ne hu he) hfront hxcl)
  · by_cases he : x = w.param D.time
    · exact Or.inr (Set.mem_singleton_iff.mpr he)
    · exact Or.inl ⟨⟨⟨hx, hxm⟩, hβcl hxcl, hxm⟩, fun h ↦ he h⟩

theorem _root_.Topo.MarkedSphere.HatcherSurgery.CutData.stem_on_frontier {E : Set Space} (hE : frontier E = D.raw.carrier)
    (u : unitInterval) (hu : u ≤ D.time) : w.param u ∈ frontier E := by
  rw [hE, D.raw_carrier]
  obtain ⟨s, hs⟩ := affI_surj D.time_pos ⟨u.2.1, hu⟩
  exact Or.inl ⟨s, by change w.param (affI 0 D.time s) = w.param u; rw [hs]⟩

theorem _root_.Topo.MarkedSphere.HatcherSurgery.CutData.residual_supported {E : Set Space} (hE : frontier E = D.raw.carrier) :
    (D.raw.carrier \ marks) ∩ closure (β.interior ∩ interior E) ⊆ D.exceptional := by
  have hfront := D.stem_on_frontier (β := β) hE
  have hβcl : closure (β.interior ∩ interior E) ⊆ β.1 := closure_minimal
    (fun _ hx ↦ hx.1.1) (arc_carrier_closed β)
  rintro x ⟨⟨hx, hxm⟩, hxcl⟩
  rw [D.raw_carrier] at hx
  rcases hx with ⟨s, rfl⟩ | hx
  · have hu := (affI_mem_Icc D.time_pos.le s).2
    by_cases he : affI 0 D.time s = D.time
    · exact Or.inr (Set.mem_singleton_iff.mpr (by change w.param (affI 0 D.time s) = _; rw [he]))
    · exact False.elim (initial_segment_misses_residual w (lt_of_le_of_ne hu he) hfront hxcl)
  · by_cases he : x = w.param D.time
    · exact Or.inr (Set.mem_singleton_iff.mpr he)
    · exact Or.inl ⟨⟨⟨hx, hxm⟩, hβcl hxcl, hxm⟩, fun h ↦ he h⟩

end CutData

theorem guarded_boundary_push {E : Set Space} (P : DiskPatch E) (a : ProperArc)
    (hfront : a.carrier ⊆ frontier E) (ha : Essential a.carrier)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (β : Arc) {S K U : Set Space} (hS : IsClosed S) (hmS : marks ⊆ S)
    (haS : Disjoint (a.carrier \ marks) S)
    (hres : (a.carrier \ marks) ∩ closure (β.interior ∩ interior E) ⊆ K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ b : EssentialArc, classOf b = classOf (⟨a.toArc, ha⟩ : EssentialArc) ∧
      b.1.interior ⊆ interior E ∧ Disjoint b.1.interior S ∧
      b.1.interior ∩ β.interior ⊆ U := by
  let S' := S ∪ (closure (β.interior ∩ interior E) ∩ Uᶜ)
  have hS' : IsClosed S' := hS.union (isClosed_closure.inter hU.isClosed_compl)
  have hmS' : marks ⊆ S' := hmS.trans Set.subset_union_left
  have haS' : Disjoint (a.carrier \ marks) S' := by
    apply Set.disjoint_left.mpr
    intro x hx hxS
    rcases hxS with hxS | ⟨hxc, hxn⟩
    · exact Set.disjoint_left.mp haS hx hxS
    · exact hxn (hKU (hres ⟨hx, hxc⟩))
  obtain ⟨b, hH, hbi, hbS⟩ := exists_adaptive_boundary_push P a hfront hS' hmS' haS'
  have hi := ambient_of_properlyHomotopic ci cl ha ⟨a, b, rfl, rfl, hH⟩
  let b' : EssentialArc := ⟨b.toArc, (isotopic_essential hi).mp ha⟩
  refine ⟨b', ((classOf_eq_iff (⟨a.toArc, ha⟩ : EssentialArc) b').mpr hi).symm,
    hbi, hbS.mono_right Set.subset_union_left, ?_⟩
  rintro x ⟨hxb, hxβ⟩
  by_contra hxU
  exact Set.disjoint_left.mp hbS hxb (Or.inr ⟨subset_closure ⟨hxβ, hbi hxb⟩, hxU⟩)

theorem outside_guard_of_subset {a β : Arc} {U D : Set Space}
    (hcross : a.interior ∩ β.interior ⊆ U) (hUD : U ⊆ D) :
    Disjoint (a.interior \ D) β.interior :=
  Set.disjoint_left.mpr (fun _ hx hy ↦ hx.2 (hUD (hcross ⟨hx.1, hy⟩)))

namespace FiniteFirstCut
variable {ht : RelativeTameness} {hg : GraphGeneralPosition}
  {β : EssentialArc} {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}
  {w : SegmentWitness β.1.1} (P : HatcherSurgery.FiniteFirstCut ht hg β F hF f w)

theorem _root_.Topo.MarkedSphere.HatcherSurgery.FiniteFirstCut.exists_guarded_source_on_side
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    {E : Set Space} (PE : DiskPatch E) (hfront : P.cut.data.raw.carrier ⊆ frontier E)
    (hfree : Disjoint P.cut.oldParam.toArc.interior (interior E))
    {U : Set Space} (hU : IsOpen U) (hcover : P.cut.data.exceptional ⊆ U) :
    ∃ b : EssentialArc, classOf b = classOf P.cut.arc ∧
      b.1.interior ⊆ interior E ∧ b.1.interior ∩ β.1.interior ⊆ U ∧
      ∀ v ∈ affectedLabels F hF f P.source,
        Disjoint b.1.interior (P.family.rep v).1.interior := by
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
  obtain ⟨b, hb, hbi, hbS, hbU⟩ := guarded_boundary_push PE P.cut.data.raw
    hfront P.cut.essential ci cl β.1 hS hmS hrawS
    (P.cut.data.residual_supported_of_subset hfront) hU hcover
  refine ⟨b, hb, hbi, hbU, ?_⟩
  intro v hv
  by_cases he : v = f.toFun P.source
  · rw [he, P.source_image]
    have hparam : P.cut.oldParam.toArc = (P.family.rep P.firstHit.selected).1 :=
      Subtype.ext P.cut.old_carrier
    rw [← hparam]
    exact hfree.symm.mono_left hbi
  · have hvrel : v ∈ relevantLabels F hF f P.source := Finset.mem_erase.mpr ⟨he, hv⟩
    apply hbS.mono_right
    intro x hx
    exact Or.inl (Set.mem_iUnion.mpr ⟨⟨v, hvrel⟩, hx.1⟩)

theorem _root_.Topo.MarkedSphere.HatcherSurgery.FiniteFirstCut.exists_guarded_loop_source (hJ : JordanSchoenflies)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hloop : P.cut.data.raw.first = P.cut.data.raw.last)
    {U : Set Space} (hU : IsOpen U) (hcover : P.cut.data.exceptional ⊆ U) :
    ∃ E : Set Space, ∃ PE : DiskPatch E, ∃ b : EssentialArc,
      frontier E = P.cut.data.raw.carrier ∧ classOf b = classOf P.cut.arc ∧
      b.1.interior ⊆ interior E ∧ b.1.interior ∩ β.1.interior ⊆ U ∧
      ∀ v ∈ affectedLabels F hF f P.source, Disjoint b.1.interior (P.family.rep v).1.interior := by
  obtain ⟨E, ⟨PE⟩, hE, hfree⟩ := P.cut.data.exists_old_free_disk_side hJ hloop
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
  obtain ⟨b, hb, hbi, hbS, hbU⟩ := guarded_boundary_push PE P.cut.data.raw
    (by rw [hE]) P.cut.essential ci cl β.1 hS hmS hrawS
    (P.cut.data.residual_supported hE) hU hcover
  refine ⟨E, PE, b, hE, hb, hbi, hbU, ?_⟩
  intro v hv
  by_cases he : v = f.toFun P.source
  · rw [he, P.source_image]
    have hparam : P.cut.oldParam.toArc = (P.family.rep P.firstHit.selected).1 :=
      Subtype.ext P.cut.old_carrier
    rw [← hparam]
    exact hfree.symm.mono_left hbi
  · have hvrel : v ∈ relevantLabels F hF f P.source := Finset.mem_erase.mpr ⟨he, hv⟩
    apply hbS.mono_right
    intro x hx
    exact Or.inl (Set.mem_iUnion.mpr ⟨⟨v, hvrel⟩, hx.1⟩)

end FiniteFirstCut
end Topo.MarkedSphere.HatcherSurgery.Connection
