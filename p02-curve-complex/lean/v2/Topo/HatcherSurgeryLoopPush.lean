import Topo.HatcherSurgeryAdaptivePush

/-! For a loop-shaped raw branch, choose the disk side missing the remaining
old half-arc. The adaptive boundary push then avoids the old arc as well as
all compatible spectator representatives, including shared marked endpoints.
No claim about crossings with beta is made. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition Topo.PLBigonSurgery Complex.FiniteSurgeryChain
local instance (priority := 10000) : DecidableEq Vertex := Classical.decEq Vertex

theorem proper_injective_at_interior (a : ProperArc) {s t : unitInterval}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) (he : a.param s = a.param t) : s = t := by
  rcases a.simple s t he with he | he | he
  · exact he
  · exact False.elim (hs0 he.1)
  · exact False.elim (hs1 he.1)

namespace CutData
variable {Z : Set Space} {w : SegmentWitness Z} {a : ProperArc} (D : CutData w a)

theorem stem_old_intersection {s : unitInterval} (hx : D.stem s ∈ a.carrier \ marks) :
    D.stem s = w.param D.time := by
  by_cases hs : s = 1
  · subst s
    change w.param (affI 0 D.time 1) = _
    rw [affI_one]
  exfalso
  apply D.before _ (lt_of_le_of_ne (affI_mem_Icc D.time_pos.le s).2
    (fun he ↦ hs (affI_injective D.time_pos (he.trans (affI_one 0 D.time).symm))))
  exact hx

def forwardInterior : Set Space := a.param '' Set.Ioo D.oldTime 1

theorem forwardInterior_connected : IsConnected D.forwardInterior :=
  (isConnected_Ioo D.oldTime_lt_one).image a.param a.param.continuous.continuousOn

theorem forwardInterior_disjoint_raw : Disjoint D.forwardInterior D.raw.carrier := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s, hs, rfl⟩ hx
  have hs0 : s ≠ 0 := ne_of_gt (D.oldTime_pos.trans hs.1)
  have hs1 : s ≠ 1 := ne_of_lt hs.2
  have hm := a.avoids s hs0 hs1
  rw [D.raw_carrier] at hx
  rcases hx with ⟨u, hu⟩ | ⟨u, hu⟩
  · have he := D.stem_old_intersection (s := u) ⟨⟨s, hu.symm⟩, hu.symm ▸ hm⟩
    have hpar := proper_injective_at_interior a hs0 hs1 (hu.symm.trans (he.trans D.hit))
    exact hs.1.ne' hpar
  · have hpar := proper_injective_at_interior a hs0 hs1 hu.symm
    have hb := affI_mem_Icc D.oldTime_pos.le (unitInterval.symm u)
    rw [← affI_symm] at hb
    exact hs.1.not_ge (hpar ▸ hb.2)

theorem old_disjoint_side (J : JordanSides D.raw.carrier) (b : Bool)
    (hforward : D.forwardInterior ⊆ J.side (!b)) :
    Disjoint a.toArc.interior (J.side b) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨⟨s, rfl⟩, hm⟩ hx
  have hs0 : s ≠ 0 := by
    intro he
    exact hm (by rw [he, a.start]; exact Set.mem_range_self _)
  have hs1 : s ≠ 1 := by
    intro he
    exact hm (by rw [he, a.finish]; exact Set.mem_range_self _)
  by_cases hs : s ≤ D.oldTime
  · have hraw : a.param s ∈ D.raw.carrier := by
      rw [D.raw_carrier]
      obtain ⟨u, hu⟩ := affI_surj D.oldTime_pos ⟨s.2.1, hs⟩
      refine Or.inr ⟨unitInterval.symm u, ?_⟩
      change a.param (affI D.oldTime 0 (unitInterval.symm u)) = a.param s
      rw [affI_symm, unitInterval.symm_symm, hu]
    have hcompl : a.param s ∈ D.raw.carrierᶜ := by
      rw [← J.cover]
      cases b
      · exact Or.inl hx
      · exact Or.inr hx
    exact hcompl hraw
  · have hother := hforward ⟨s, ⟨not_le.mp hs, lt_of_le_of_ne s.2.2 hs1⟩, rfl⟩
    cases b
    · exact Set.disjoint_left.mp J.disjoint hx hother
    · exact Set.disjoint_left.mp J.disjoint hother hx

theorem exists_old_free_disk_side (hJ : JordanSchoenflies)
    (hloop : D.raw.first = D.raw.last) :
    ∃ E : Set Space, Nonempty (DiskPatch E) ∧
      frontier E = D.raw.carrier ∧ Disjoint a.toArc.interior (interior E) := by
  let cw := D.raw.circle hloop
  obtain ⟨J⟩ := hJ ⟨cw.param, cw.continuous⟩ cw.injective
  change JordanSides (Set.range cw.param) at J
  rw [cw.image] at J
  have hcover : D.forwardInterior ⊆ J.side false ∪ J.side true := by
    rw [J.cover]
    intro x hx hraw
    exact Set.disjoint_left.mp D.forwardInterior_disjoint_raw hx hraw
  have hsides := D.forwardInterior_connected.isPreconnected.subset_or_subset
    (J.open_side false) (J.open_side true) J.disjoint hcover
  rcases hsides with hside | hside
  · refine ⟨closure (J.side true), ⟨J.legal_diskPatch true⟩,
      J.legal_closedSide_frontier true, ?_⟩
    rw [J.legal_closedSide_interior]
    exact D.old_disjoint_side J true hside
  · refine ⟨closure (J.side false), ⟨J.legal_diskPatch false⟩,
      J.legal_closedSide_frontier false, ?_⟩
    rw [J.legal_closedSide_interior]
    exact D.old_disjoint_side J false hside

theorem exists_loop_push (hJ : JordanSchoenflies) (ci : InteriorEndpointIsotopy)
    (cl : BasedLoopIsotopySplit) (hloop : D.raw.first = D.raw.last)
    (he : Essential D.raw.carrier) {S : Set Space} (hS : IsClosed S)
    (hmS : marks ⊆ S) (hrawS : Disjoint (D.raw.carrier \ marks) S) :
    ∃ b : EssentialArc, classOf b = classOf (⟨D.raw.toArc, he⟩ : EssentialArc) ∧
      Disjoint b.1.interior a.toArc.interior ∧ Disjoint b.1.interior S := by
  obtain ⟨E, ⟨P⟩, hE, hfree⟩ := D.exists_old_free_disk_side hJ hloop
  obtain ⟨b, hH, hbi, hbs⟩ := exists_adaptive_boundary_push P D.raw
    (by rw [hE]) hS hmS hrawS
  have hi := ambient_of_properlyHomotopic ci cl he ⟨D.raw, b, rfl, rfl, hH⟩
  let b' : EssentialArc := ⟨b.toArc, (isotopic_essential hi).mp he⟩
  refine ⟨b', ((classOf_eq_iff (⟨D.raw.toArc, he⟩ : EssentialArc) b').mpr hi).symm,
    ?_, hbs⟩
  exact hfree.symm.mono_left hbi

end CutData

namespace FiniteFirstCut
variable {ht : RelativeTameness} {hg : GraphGeneralPosition}
  {β : EssentialArc} {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}
  {w : SegmentWitness β.1.1} (P : FiniteFirstCut ht hg β F hF f w)

/-- A genuine replacement representative compatible with every affected old
simplex, including the selected old class. Still no beta crossing bound. -/
theorem exists_loop_geometric_replacement (hJ : JordanSchoenflies)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hloop : P.cut.data.raw.first = P.cut.data.raw.last) :
    ∃ b : EssentialArc, classOf b = classOf P.cut.arc ∧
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
  obtain ⟨b, hb, hbold, hbS⟩ := P.cut.data.exists_loop_push hJ ci cl hloop
    P.cut.essential hS hmS hrawS
  refine ⟨b, hb, ?_⟩
  intro v hv
  by_cases he : v = f.toFun P.source
  · rw [he, P.source_image]
    have hparam : P.cut.oldParam.toArc = (P.family.rep P.firstHit.selected).1 :=
      Subtype.ext P.cut.old_carrier
    rw [← hparam]
    exact hbold
  · have hvrel : v ∈ relevantLabels F hF f P.source := Finset.mem_erase.mpr
      ⟨he, hv⟩
    apply hbS.mono_right
    intro x hx
    exact Or.inl (Set.mem_iUnion.mpr ⟨⟨v, hvrel⟩, hx.1⟩)

theorem exists_loop_joined_replacement (hJ : JordanSchoenflies)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hloop : P.cut.data.raw.first = P.cut.data.raw.last) :
    ∃ b : EssentialArc, classOf b = classOf P.cut.arc ∧
      ∀ t ∈ F.faces, P.source ∈ t → insert (classOf b) (t.image f.toFun) ∈ A.faces := by
  obtain ⟨b, hb, hd⟩ := P.exists_loop_geometric_replacement hJ ci cl hloop
  refine ⟨b, hb, ?_⟩
  intro t ht hu
  exact join_face_of_representatives P.family (face_image_subset F hF f ht)
    (f.map_face t ht) b (fun v hv ↦ hd v (mem_affectedLabels.mpr ⟨t, ht, hu, hv⟩))

end FiniteFirstCut
end Topo.MarkedSphere.HatcherSurgery
