import Topo.HatcherSurgeryRetained
import Topo.PLBigonSurgeryCornerDisc

/-! One finite obstacle set for all affected simplices, and a common
spectator-free round chart at the selected crossing. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition Complex.FiniteSurgeryChain
local instance (priority := 10000) : DecidableEq Vertex := Classical.decEq Vertex

def affectedLabels (F : Complex Vertex) (hF : F.faces.Finite)
    (f : VertexMap F A) (u : Vertex) : Finset Vertex :=
  (hF.toFinset.filter (fun t ↦ u ∈ t)).biUnion (fun t ↦ t.image f.toFun)

theorem mem_affectedLabels {F : Complex Vertex} {hF : F.faces.Finite}
    {f : VertexMap F A} {u v : Vertex} :
    v ∈ affectedLabels F hF f u ↔ ∃ t ∈ F.faces, u ∈ t ∧ v ∈ t.image f.toFun := by
  simp only [affectedLabels, Finset.mem_biUnion, Finset.mem_filter, hF.mem_toFinset]
  constructor
  · rintro ⟨t, ⟨ht, hu⟩, hv⟩
    exact ⟨t, ht, hu, hv⟩
  · rintro ⟨t, ht, hu, hv⟩
    exact ⟨t, ⟨ht, hu⟩, hv⟩

theorem affected_subset_image {F : Complex Vertex} {hF : F.faces.Finite}
    {f : VertexMap F A} {u : Vertex} :
    affectedLabels F hF f u ⊆ finiteVertexImage F hF f := by
  intro v hv
  obtain ⟨t, ht, _, hv⟩ := mem_affectedLabels.mp hv
  exact face_image_subset F hF f ht hv

theorem affected_edge {F : Complex Vertex} {hF : F.faces.Finite}
    {f : VertexMap F A} {u v : Vertex} (hv : v ∈ affectedLabels F hF f u) :
    {f.toFun u, v} ∈ A.faces := by
  obtain ⟨t, ht, hu, hv⟩ := mem_affectedLabels.mp hv
  exact A.downward (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Finset.mem_image.mpr ⟨u, hu, rfl⟩, hv⟩) (f.map_face t ht)

def relevantLabels (F : Complex Vertex) (hF : F.faces.Finite)
    (f : VertexMap F A) (u : Vertex) : Finset Vertex :=
  (affectedLabels F hF f u).erase (f.toFun u)

theorem arc_carrier_closed (a : Arc) : IsClosed a.1 := by
  rcases a.2 with h | h
  · obtain ⟨w⟩ := h
    rw [← w.image]
    exact w.isClosedEmbedding.isClosed_range
  · obtain ⟨w⟩ := h
    rw [← w.image]
    exact w.isClosedEmbedding.isClosed_range

def relevantCarrier {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {β : EssentialArc} {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}
    (J : JointMinimalFamily ht hg β (finiteVertexImage F hF f)) (u : Vertex) : Set Space :=
  ⋃ v : {v : Vertex // v ∈ relevantLabels F hF f u}, (J.rep v.1).1.1

theorem relevantCarrier_closed {ht : RelativeTameness} {hg : GraphGeneralPosition}
    {β : EssentialArc} {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}
    (J : JointMinimalFamily ht hg β (finiteVertexImage F hF f)) (u : Vertex) :
    IsClosed (relevantCarrier J u) :=
  isClosed_iUnion_of_finite (fun v ↦ arc_carrier_closed (J.rep v.1).1)

namespace FirstHit
variable {ht : RelativeTameness} {hg : GraphGeneralPosition}
  {β : EssentialArc} {F : Complex Vertex} {hF : F.faces.Finite} {f : VertexMap F A}
  {J : JointMinimalFamily ht hg β (finiteVertexImage F hF f)}
  {w : SegmentWitness β.1.1} (H : FirstHit J w)

theorem hit_not_relevant (u : Vertex) (huf : f.toFun u = H.selected) :
    w.param H.time ∉ relevantCarrier J u := by
  intro hx
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
  have hv' := Finset.mem_erase.mp v.2
  have he := affected_edge hv'.2
  rw [huf] at he
  exact H.compatible_not_at_hit (affected_subset_image hv'.2)
    (fun hn ↦ hv'.1 (hn.symm.trans huf.symm)) he ⟨hv, H.hit.1.2⟩

theorem relevant_ne_base (u : Vertex) (huf : f.toFun u = H.selected)
    {v : Vertex} (hv : v ∈ relevantLabels F hF f u) : v ≠ classOf β := by
  have he := affected_edge (Finset.mem_erase.mp hv).2
  rw [huf] at he
  exact H.compatible_ne_base he

/-- A single corner chart avoids every relevant old representative, even
when representatives from different affected faces intersect elsewhere. -/
theorem exists_clean_corner (u : Vertex) (huf : f.toFun u = H.selected)
    {O : Set Space} (hO : IsOpen O) (hxO : w.param H.time ∈ O) :
    ∃ C : C(GenusTwo.Disk, Space), Function.Injective C ∧
      C ⟨0, by simp⟩ = w.param H.time ∧ Set.range C ⊆ O ∧
      Disjoint (Set.range C) marks ∧
      Disjoint (Set.range C) (relevantCarrier J u) ∧
      (∀ z, C z ∈ β.1.1 ↔ z.1.im = 0) ∧
      (∀ z, C z ∈ (J.rep H.selected).1.1 ↔ z.1.re = 0) := by
  have hx := (J.transverse_base H.selected_mem H.selected_ne_base).symm.2 _ H.hit
  obtain ⟨C, hi, h0, hr, hm, hb, ha⟩ := Topo.PLBigonSurgery.exists_corner_disc hx
    (hO.inter (relevantCarrier_closed J u).isOpen_compl)
    ⟨hxO, H.hit_not_relevant u huf⟩
  exact ⟨C, hi, h0, fun x hx ↦ (hr hx).1, hm,
    Set.disjoint_left.mpr (fun x hx hv ↦ (hr hx).2 hv), hb, ha⟩

end FirstHit
end Topo.MarkedSphere.HatcherSurgery
