import Topo.HatcherSurgeryBranchAlgebra

/-! The discrete rank bound consumes a geometric crossing pairing omitting
the selected crossing. The pairing is data; its existence is not postulated. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition Complex.FiniteSurgeryChain
local instance (priority := 10000) : DecidableEq Vertex := Classical.decEq Vertex

theorem crossingCount_lt_of_omitted {a a' β : Arc} {x : Space}
    (hf : FiniteCrossings a β) (hx : x ∈ a.interior ∩ β.interior)
    (e : {y : Space // y ∈ a'.interior ∩ β.interior} ↪
      {y : Space // y ∈ a.interior ∩ β.interior})
    (he : ∀ y, (e y).1 ≠ x) : crossingCount a' β < crossingCount a β := by
  let target := (a.interior ∩ β.interior) \ {x}
  let e' : {y : Space // y ∈ a'.interior ∩ β.interior} ↪ target := {
    toFun y := ⟨(e y).1, (e y).2, he y⟩
    inj' := by
      intro u v h
      apply e.injective
      exact congrArg (fun z : target ↦ (⟨z.1, z.2.1⟩ :
        {y : Space // y ∈ a.interior ∩ β.interior})) h }
  let := (hf.1.sdiff (t := {x})).to_subtype
  have hle : crossingCount a' β ≤ target.ncard := Nat.card_le_card_of_injective e' e'.injective
  exact hle.trans_lt (Set.ncard_sdiff_singleton_lt_of_mem hx hf.1)

theorem rank_lt_of_omitted {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {β : EssentialArc} {s : Finset Vertex} (J : JointMinimalFamily ht hg β s)
    {v : Vertex} (hv : v ∈ s) (hn : v ≠ classOf β) (a' : EssentialArc)
    (hf' : FiniteCrossings a'.1 β.1) {x : Space}
    (hx : x ∈ (J.rep v).1.interior ∩ β.1.interior)
    (e : {y : Space // y ∈ a'.1.interior ∩ β.1.interior} ↪
      {y : Space // y ∈ (J.rep v).1.interior ∩ β.1.interior})
    (he : ∀ y, (e y).1 ≠ x) :
    crossingRank ht hg β (classOf a') < crossingRank ht hg β v := by
  have hle := crossingRank_le ht hg β (classOf a') ⟨a', rfl, hf', rfl⟩
  have hlt := crossingCount_lt_of_omitted (J.transverse_base hv hn) hx e he
  rw [J.minimal v hv hn] at hlt
  exact hle.trans_lt hlt

theorem join_face_of_representatives {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {β : EssentialArc} {s : Finset Vertex} (J : JointMinimalFamily ht hg β s)
    {t : Finset Vertex} (hts : t ⊆ s) (htA : t ∈ A.faces) (a' : EssentialArc)
    (hd : ∀ v ∈ t, Disjoint a'.1.interior (J.rep v).1.interior) :
    insert (classOf a') t ∈ A.faces := by
  by_cases hm : classOf a' ∈ t
  · simpa only [Finset.insert_eq_of_mem hm] using htA
  let r : Vertex → EssentialArc := fun v ↦ if v = classOf a' then a' else J.rep v
  have hr : ∀ v ∈ insert (classOf a') t, classOf (r v) = v := by
    intro v hv
    rcases Finset.mem_insert.mp hv with hv | hv
    · subst v
      simp only [r, ite_eq_left rfl]
    · have hn : v ≠ classOf a' := fun h ↦ hm (h ▸ hv)
      simp only [r, ite_eq_right hn]
      exact J.class_eq_on (hts hv)
  refine ⟨r, hr, ?_⟩
  intro v hv z hz hn
  rcases Finset.mem_insert.mp hv with hv | hv <;>
    rcases Finset.mem_insert.mp hz with hz | hz
  · exact False.elim (hn (hv.trans hz.symm))
  · subst v
    have hzn : z ≠ classOf a' := fun h ↦ hm (h ▸ hz)
    simpa only [r, ite_eq_left rfl, ite_eq_right hzn] using hd z hz
  · subst z
    have hvn : v ≠ classOf a' := fun h ↦ hm (h ▸ hv)
    simpa only [r, ite_eq_left rfl, ite_eq_right hvn] using (hd v hv).symm
  · have hvn : v ≠ classOf a' := fun h ↦ hm (h ▸ hv)
    have hzn : z ≠ classOf a' := fun h ↦ hm (h ▸ hz)
    simp only [r, ite_eq_right hvn, ite_eq_right hzn]
    exact (J.realizes_face hts htA).2 v hv z hz hn

/-- Assembly from one exhibited new essential arc and its actual geometry.
This theorem supplies no new-arc existence principle. In particular, `hd`
includes the old selected representative in every affected simplex. -/
def surgeryStep_of_geometric_data {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {β : EssentialArc} {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}
    (J : JointMinimalFamily ht hg β (finiteVertexImage F hF f))
    (w : SegmentWitness β.1.1) (H : FirstHit J w)
    (u : Vertex) (hu : u ∈ finiteLabels F hF) (huf : f.toFun u = H.selected)
    (a' : EssentialArc) (hf' : FiniteCrossings a'.1 β.1)
    (e : {y : Space // y ∈ a'.1.interior ∩ β.1.interior} ↪
      {y : Space // y ∈ (J.rep H.selected).1.interior ∩ β.1.interior})
    (he : ∀ y, (e y).1 ≠ w.param H.time)
    (hd : ∀ t ∈ F.faces, u ∈ t → ∀ v ∈ t.image f.toFun,
      Disjoint a'.1.interior (J.rep v).1.interior) :
    SurgeryStep ht hg β F hF f where
  source := u
  replacement := classOf a'
  source_used := hu
  lower := huf.symm ▸ rank_lt_of_omitted J H.selected_mem H.selected_ne_base a' hf'
    ⟨H.hit.2, H.hit.1⟩ e he
  joined t ht hu' := join_face_of_representatives J (face_image_subset F hF f ht)
    (f.map_face t ht) a' (hd t ht hu')

end Topo.MarkedSphere.HatcherSurgery
