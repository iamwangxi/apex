import Topo.RibbonArcConnectivity

/-! A vertex disk can meet only edges incident to its marked center.
Consequently a restored vertex disk avoids every retained edge. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs

theorem arc_connected (a : Arc) : IsConnected a.1 := by
  have hc := (arc_interior_connected a).closure
  rwa [arc_closure_interior] at hc

end Topo.RealRibbon

namespace Topo.ClassicalInputs.RegularNeighborhood
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} (N : RegularNeighborhood G)

theorem band_nonincident_disk (e : E) (v : G.Vertex) (hv : v.1 ∉ (G.arc e).ends) :
    Disjoint (Set.range (N.band e)) (Set.range (N.vertexDisk v)) := by
  have ht : N.tail e ≠ v := by
    intro h
    apply hv
    rw [N.ends e, h]
    simp
  have hh : N.head e ≠ v := by
    intro h
    apply hv
    rw [N.ends e, h]
    simp
  apply Set.disjoint_iff_inter_eq_empty.mpr
  rw [N.attach e v]
  simp [ht, hh]

theorem arc_nonincident_disk (e : E) (v : G.Vertex) (hv : v.1 ∉ (G.arc e).ends) :
    Disjoint (G.arc e).1 (Set.range (N.vertexDisk v)) := by
  let D := Set.range (N.vertexDisk v)
  have hclosed : IsClosed D := (N.vertex_embedding v).isClosed_range
  have hf : Disjoint (G.arc e).1 (frontier D) := by
    apply Set.disjoint_left.mpr
    intro y hya hyf
    have hyd : y ∈ D := hclosed.closure_eq ▸ hyf.1
    have hni : y ∉ ⋃ w, interior (Set.range (N.vertexDisk w)) := by
      intro hi
      obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hi
      by_cases h : w = v
      · subst w
        exact hyf.2 hw
      · exact Set.disjoint_left.mp (N.vertex_disjoint v w (Ne.symm h))
          hyd (interior_subset hw)
    have he : y ∈ Set.range (fun t ↦ N.band e (t, mid)) :=
      N.core e ▸ (show y ∈ (G.arc e).1 \ (⋃ w, interior (Set.range (N.vertexDisk w))) from
        ⟨hya, hni⟩)
    obtain ⟨t, rfl⟩ := he
    exact Set.disjoint_left.mp (N.band_nonincident_disk e v hv) ⟨(t, mid), rfl⟩ hyd
  have hcover : (G.arc e).1 ⊆ interior D ∪ Dᶜ := by
    intro y hy
    by_cases hd : y ∈ D
    · apply Or.inl
      by_contra hi
      exact Set.disjoint_left.mp hf hy ⟨hclosed.closure_eq.symm ▸ hd, hi⟩
    · exact Or.inr hd
  have hd : Disjoint (interior D) Dᶜ :=
    Set.disjoint_left.mpr (fun _ hx hn ↦ hn (interior_subset hx))
  rcases (arc_connected (G.arc e)).isPreconnected.subset_or_subset isOpen_interior
    hclosed.isOpen_compl hd hcover with h | h
  · exfalso
    have htarc : mark (N.tail e).1 ∈ (G.arc e).1 := by
      apply (mem_endpoints _ _).mp
      change (N.tail e).1 ∈ (G.arc e).ends
      rw [N.ends e]
      simp
    have htv : N.tail e ≠ v := by
      intro he
      apply hv
      rw [N.ends e, he]
      simp
    have htd : mark (N.tail e).1 ∈ Set.range (N.vertexDisk (N.tail e)) :=
      ⟨discCenter, N.vertex_center _⟩
    exact Set.disjoint_left.mp (N.vertex_disjoint _ _ htv) htd (interior_subset (h htarc))
  · exact Set.disjoint_left.mpr (fun _ ha hb ↦ h ha hb)

theorem restored_vertex_disk_subset (Q : Finset E) (v : G.Vertex)
    (hv : v.1 ∉ usedMarks G Q) : Set.range (N.vertexDisk v) ⊆ (retainedGraph G Q)ᶜ := by
  intro x hx
  rintro (he | ⟨w, hw, he⟩)
  · obtain ⟨e, he⟩ := Set.mem_iUnion.mp he
    obtain ⟨heQ, hxe⟩ := Set.mem_iUnion.mp he
    have hve : v.1 ∉ (G.arc e).ends := fun h ↦ hv (Finset.mem_biUnion.mpr ⟨e, heQ, h⟩)
    exact Set.disjoint_left.mp (N.arc_nonincident_disk e v hve) hxe hx
  · obtain ⟨e, heQ, hwe⟩ := Finset.mem_biUnion.mp hw
    have hwG := G.endpoints_mem e hwe
    have hwn : w ≠ v.1 := fun h ↦ hv (h ▸ Finset.mem_biUnion.mpr ⟨e, heQ, hwe⟩)
    have hwx : x ∈ Set.range (N.vertexDisk ⟨w, hwG⟩) := ⟨discCenter,
      (N.vertex_center ⟨w, hwG⟩).trans he⟩
    exact Set.disjoint_left.mp (N.vertex_disjoint _ _
      (fun h ↦ hwn (congrArg Subtype.val h))) hwx hx

theorem vertex_disk_connected (v : G.Vertex) : IsConnected (Set.range (N.vertexDisk v)) := by
  have hc : IsConnected (Metric.closedBall (0 : Plane) 1) := Metric.isConnected_closedBall (by norm_num)
  letI : ConnectedSpace ClosedDisc := isConnected_iff_connectedSpace.mp hc
  exact isConnected_range (N.vertex_embedding v).continuous

theorem restored_vertex_disk_one_component (Q : Finset E) (v : G.Vertex)
    (hv : v.1 ∉ usedMarks G Q) :
    ∃ C : Components (retainedGraph G Q)ᶜ, Set.range (N.vertexDisk v) ⊆ C.1 := by
  have hm : mark v.1 ∈ Set.range (N.vertexDisk v) := ⟨discCenter, N.vertex_center v⟩
  have hs := N.restored_vertex_disk_subset Q v hv
  exact ⟨⟨connectedComponentIn (retainedGraph G Q)ᶜ (mark v.1), mark v.1, hs hm, rfl⟩,
    (N.vertex_disk_connected v).isPreconnected.subset_connectedComponentIn hm hs⟩

end Topo.ClassicalInputs.RegularNeighborhood
