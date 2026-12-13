import Topo.HatcherSurgeryRawCut

/-! First-hit data from the JointMinimalPosition joint family, including spectator safety.
No general-position assumption excluding triple crossings is used. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition Topo.PLBigonSurgery Complex.FiniteSurgeryChain
local instance (priority := 10000) : DecidableEq Vertex := Classical.decEq Vertex

structure FirstHit {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {β : EssentialArc} {s : Finset Vertex}
    (J : JointMinimalFamily ht hg β s) (w : SegmentWitness β.1.1) where
  time : unitInterval
  selected : Vertex
  selected_mem : selected ∈ s
  selected_ne_base : selected ≠ classOf β
  time_zero : time ≠ 0
  time_one : time ≠ 1
  hit : w.param time ∈ β.1.interior ∩ (J.rep selected).1.interior
  before : ∀ u, u < time → ∀ v ∈ J.activeLabels,
    w.param u ∉ (J.rep v).1.interior
  positive : 0 < crossingRank ht hg β selected

theorem exists_firstHit {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {β : EssentialArc} {s : Finset Vertex} (J : JointMinimalFamily ht hg β s)
    (w : SegmentWitness β.1.1)
    (hn : (β.1.interior ∩ ⋃ v : {v : Vertex // v ∈ J.activeLabels},
      (J.rep v.1).1.interior).Nonempty) : Nonempty (FirstHit J w) := by
  obtain ⟨t, v, h0, h1, hh, hb, hp⟩ := J.first_crossing w hn
  exact ⟨⟨t, v.1, (Finset.mem_erase.mp v.2).2, (Finset.mem_erase.mp v.2).1,
    h0, h1, hh, fun u hu v hv ↦ hb u hu ⟨v, hv⟩, hp⟩⟩

theorem crossing_union_nonempty_of_positive {ht : RelativeTameness}
    {hg : GraphGeneralPosition} {β : EssentialArc}
    {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}
    (J : JointMinimalFamily ht hg β (finiteVertexImage F hF f))
    (hp : 0 < finiteComplexity ht hg β F hF f) :
    (β.1.interior ∩ ⋃ v : {v : Vertex // v ∈ J.activeLabels},
      (J.rep v.1).1.interior).Nonempty := by
  by_contra hn
  have hz : ∀ u ∈ finiteLabels F hF, crossingRank ht hg β (f.toFun u) = 0 := by
    intro u hu
    by_cases he : f.toFun u = classOf β
    · rw [he, crossingRank_self]
    have hv : f.toFun u ∈ finiteVertexImage F hF f := Finset.mem_image.mpr ⟨u, hu, rfl⟩
    apply (J.rank_zero_iff_disjoint hv he).mpr
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hn ⟨x, hy, Set.mem_iUnion.mpr ⟨⟨f.toFun u, Finset.mem_erase.mpr ⟨he, hv⟩⟩, hx⟩⟩
  have hz' : finiteComplexity ht hg β F hF f = 0 := by
    change (∑ u ∈ finiteLabels F hF, crossingRank ht hg β (f.toFun u)) = 0
    exact Finset.sum_eq_zero hz
  exact hp.ne' hz'

namespace FirstHit
variable {ht : RelativeTameness} {hg : GraphGeneralPosition}
  {β : EssentialArc} {s : Finset Vertex} {J : JointMinimalFamily ht hg β s}
  {w : SegmentWitness β.1.1} (H : FirstHit J w)

theorem base_incompatible : {H.selected, classOf β} ∉ A.faces := by
  intro he
  have hd := J.compatible H.selected (Finset.mem_insert_of_mem H.selected_mem)
    (classOf β) (Finset.mem_insert_self _ _) H.selected_ne_base he
  rw [J.base_fixed] at hd
  exact Set.disjoint_left.mp hd H.hit.2 H.hit.1

theorem compatible_not_at_hit {v : Vertex} (hv : v ∈ s) (hn : H.selected ≠ v)
    (he : {H.selected, v} ∈ A.faces) : w.param H.time ∉ (J.rep v).1.interior := by
  exact fun hh ↦ Set.disjoint_left.mp
    (J.compatible _ (Finset.mem_insert_of_mem H.selected_mem)
      _ (Finset.mem_insert_of_mem hv) hn he) H.hit.2 hh

theorem compatible_ne_base {v : Vertex} (he : {H.selected, v} ∈ A.faces) :
    v ≠ classOf β := fun h ↦ H.base_incompatible (h ▸ he)

theorem exists_cutData (a : ProperArc) (ha : a.carrier = (J.rep H.selected).1.1) :
    ∃ D : CutData w a, D.time = H.time := by
  have hmem : w.param H.time ∈ a.carrier := ha.symm ▸ H.hit.2.1
  obtain ⟨r, hr⟩ := hmem
  have hr0 : r ≠ 0 := by
    intro he
    exact H.hit.2.2 (by rw [← hr, he, a.start]; exact Set.mem_range_self _)
  have hr1 : r ≠ 1 := by
    intro he
    exact H.hit.2.2 (by rw [← hr, he, a.finish]; exact Set.mem_range_self _)
  refine ⟨⟨H.time, r, H.time_zero, H.time_one, hr0, hr1, hr.symm, ?_⟩, rfl⟩
  intro u hu
  rw [ha]
  exact H.before u hu H.selected (Finset.mem_erase.mpr
    ⟨H.selected_ne_base, H.selected_mem⟩)

/-- The two pieces of an unpushed branch avoid every distinct compatible
representative. The selected representative itself is deliberately excluded. -/
theorem raw_spectator_safe (a : ProperArc) (ha : a.carrier = (J.rep H.selected).1.1)
    (D : CutData w a) (hD : D.time = H.time)
    {v : Vertex} (hv : v ∈ s) (hn : H.selected ≠ v)
    (he : {H.selected, v} ∈ A.faces) :
    Disjoint (D.raw.carrier \ marks) (J.rep v).1.interior := by
  have hd := J.compatible _ (Finset.mem_insert_of_mem H.selected_mem)
    _ (Finset.mem_insert_of_mem hv) hn he
  apply Set.disjoint_left.mpr
  rintro x ⟨hx, hxm⟩ hxv
  rw [D.raw_carrier] at hx
  rcases hx with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · by_cases hr : r = 1
    · subst r
      change w.param (affI 0 D.time 1) ∈ (J.rep v).1.interior at hxv
      rw [affI_one, hD] at hxv
      exact H.compatible_not_at_hit hv hn he hxv
    have hlt : affI 0 D.time r < H.time := by
      rw [← hD]
      apply lt_of_le_of_ne (affI_mem_Icc D.time_pos.le r).2
      intro hh
      exact hr (affI_injective D.time_pos (hh.trans (affI_one 0 D.time).symm))
    exact H.before _ hlt v (Finset.mem_erase.mpr ⟨H.compatible_ne_base he, hv⟩) hxv
  · apply Set.disjoint_left.mp hd _ hxv
    exact ⟨ha ▸ (show a.param (affI D.oldTime 0 r) ∈ a.carrier from
      Set.mem_range_self _), hxm⟩

theorem selected_used {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}
    {J : JointMinimalFamily ht hg β (finiteVertexImage F hF f)} (H : FirstHit J w) :
    ∃ u, u ∈ finiteLabels F hF ∧ f.toFun u = H.selected :=
  Finset.mem_image.mp H.selected_mem

end FirstHit
end Topo.MarkedSphere.HatcherSurgery
