import Topo.RibbonComponentLocal

/-! A completely restored vertex disk belongs to one fixed RibbonBudget region.
No partial star or sector decomposition at a retained vertex is required. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

include P

theorem vertex_frontier_outside_interior {v : G.Vertex} {x : Space}
    (hx : x ∈ frontier (Set.range (N.vertexDisk v)))
    (hb : ∀ e, x ∉ Set.range (N.band e)) : x ∉ interior N.carrier := by
  let K : Set Space :=
    (⋃ w : {w : G.Vertex // w ≠ v}, Set.range (N.vertexDisk w.1)) ∪
      ⋃ e, Set.range (N.band e)
  have hK : IsClosed K := (isClosed_iUnion_of_finite
    (fun w : {w : G.Vertex // w ≠ v} ↦ (N.vertex_embedding w.1).isClosed_range)).union
      (isClosed_iUnion_of_finite (fun e ↦ (N.band_embedding e).isClosed_range))
  have hxd : x ∈ Set.range (N.vertexDisk v) :=
    (N.vertex_embedding v).isClosed_range.closure_eq ▸ hx.1
  have hxK : x ∉ K := by
    rintro (h | h)
    · obtain ⟨w, hw⟩ := Set.mem_iUnion.mp h
      exact Set.disjoint_left.mp (N.vertex_disjoint v w.1 w.2.symm) hxd hw
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp h
      exact hb e he
  intro hi
  have hsub : interior N.carrier ∩ Kᶜ ⊆ Set.range (N.vertexDisk v) := by
    intro y hy
    have hn : y ∈ N.carrier := interior_subset hy.1
    rw [N.union] at hn
    rcases hn with hn | hn
    · obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hn
      by_cases he : w = v
      · exact he ▸ hw
      · exact False.elim (hy.2 (Or.inl (Set.mem_iUnion.mpr ⟨⟨w, he⟩, hw⟩)))
    · exact False.elim (hy.2 (Or.inr hn))
  exact hx.2 (interior_maximal hsub (isOpen_interior.inter hK.isOpen_compl) ⟨hi, hxK⟩)

theorem face_meets_vertex_frontier (v : G.Vertex) (f : F)
    (h : (P.face f ∩ Set.range (N.vertexDisk v)).Nonempty) :
    (P.face f ∩ frontier (Set.range (N.vertexDisk v))).Nonempty := by
  obtain ⟨x, hxf, hxd⟩ := h
  obtain ⟨y, hy⟩ := (P.piece_interior f).nonempty
  have hyf := P.piece_face f hy
  have hyn : y ∉ N.carrier := by
    have h : y ∈ ⋃ g, interior (P.piece g) := Set.mem_iUnion.mpr ⟨f, hy⟩
    rwa [P.interiors_cover] at h
  have hyd : y ∉ Set.range (N.vertexDisk v) :=
    fun h ↦ hyn (P.vertex_subset_carrier v h)
  by_contra hn
  have hnot (z : Space) (hz : z ∈ P.face f) :
      z ∉ frontier (Set.range (N.vertexDisk v)) := fun h ↦ hn ⟨z, hz, h⟩
  have hcover : P.face f ⊆ interior (Set.range (N.vertexDisk v)) ∪
      (Set.range (N.vertexDisk v))ᶜ := by
    intro z hz
    by_cases hzd : z ∈ Set.range (N.vertexDisk v)
    · apply Or.inl
      by_contra hzi
      exact hnot z hz ⟨(N.vertex_embedding v).isClosed_range.closure_eq.symm ▸ hzd, hzi⟩
    · exact Or.inr hzd
  rcases (P.connected_face f).isPreconnected.subset_or_subset isOpen_interior
    (N.vertex_embedding v).isClosed_range.isOpen_compl
    (Set.disjoint_left.mpr (fun _ hi hc ↦ hc (interior_subset hi))) hcover with h | h
  · exact hyd (interior_subset (h hyf))
  · exact h hxf hxd

theorem vertex_piece_incident_side (hG : G.vertices = usedMarks G Finset.univ)
    (v : G.Vertex) (f : F) {x : Space}
    (hv : x ∈ Set.range (N.vertexDisk v)) (hp : x ∈ P.piece f) :
    ∃ e, v.1 ∈ P.ribbon.ends e ∧
      (P.side (e, false) = f ∨ P.side (e, true) = f) := by
  obtain ⟨d, hdf, hd | hd⟩ := P.boundary_dart hG f hp (P.vertex_subset_carrier v hv)
  · have he := P.vertex_band_ends d.1 v (P.sideCurve_on_band d hd) hv
    refine ⟨d.1, he, ?_⟩
    rcases d with ⟨e, b⟩
    cases b
    · exact Or.inl hdf
    · exact Or.inr hdf
  · have hdv : x ∈ Set.range (N.vertexDisk (origin N (ClassicalInputs.flip d))) := by
      have hc := frontier_subset_closure (P.sector_vertex d hd)
      rwa [(N.vertex_embedding _).isClosed_range.closure_eq] at hc
    have heq : origin N (ClassicalInputs.flip d) = v := by
      by_contra hn
      exact Set.disjoint_left.mp (N.vertex_disjoint _ _ hn) hdv hv
    have he : v.1 ∈ P.ribbon.ends d.1 := by
      rw [← heq]
      simpa only [ribbon_origin, ClassicalInputs.flip] using
        P.origin_mem_ends (ClassicalInputs.flip d)
    refine ⟨d.1, he, ?_⟩
    rcases d with ⟨e, b⟩
    cases b
    · exact Or.inl hdf
    · exact Or.inr hdf

/-- Any full-graph face that enters a vertex disk is a side of an edge
incident to that vertex. The proof crosses the disk frontier, where the
closed disk-band-piece cover and the fixed C3 boundary labels apply. -/
theorem vertex_face_incident (hG : G.vertices = usedMarks G Finset.univ)
    (v : G.Vertex) (f : F)
    (h : (P.face f ∩ Set.range (N.vertexDisk v)).Nonempty) :
    ∃ e, v.1 ∈ P.ribbon.ends e ∧
      (P.side (e, false) = f ∨ P.side (e, true) = f) := by
  obtain ⟨x, hxf, hxfr⟩ := P.face_meets_vertex_frontier v f h
  have hxd : x ∈ Set.range (N.vertexDisk v) :=
    (N.vertex_embedding v).isClosed_range.closure_eq ▸ hxfr.1
  by_cases hb : ∃ e, x ∈ Set.range (N.band e)
  · obtain ⟨e, he⟩ := hb
    exact ⟨e, P.vertex_band_ends e v he hxd, P.band_face_label e f he hxf⟩
  · have hn : x ∉ interior N.carrier := P.vertex_frontier_outside_interior hxfr
      (fun e he ↦ hb ⟨e, he⟩)
    change x ∈ (interior N.carrier)ᶜ at hn
    rw [← P.pieces_cover] at hn
    obtain ⟨g, hg⟩ := Set.mem_iUnion.mp hn
    have hxg := P.piece_mem_face hg (P.face_subset f hxf)
    have heq : g = f := by
      by_contra he
      exact Set.disjoint_left.mp (P.faces_disjoint g f he) hxg hxf
    subst g
    exact P.vertex_piece_incident_side hG v f hxd hg

theorem mark_in_vertex_disk {v : G.Vertex} {w : Mark}
    (hw : mark w ∈ Set.range (N.vertexDisk v)) : w = v.1 := by
  by_cases hwG : w ∈ G.vertices
  · have hm : mark w ∈ Set.range (N.vertexDisk ⟨w, hwG⟩) :=
      ⟨discCenter, N.vertex_center _⟩
    by_contra hn
    exact Set.disjoint_left.mp (N.vertex_disjoint ⟨w, hwG⟩ v
      (fun he ↦ hn (congrArg Subtype.val he))) hm hw
  · exact False.elim (P.unused_mark_not_carrier hwG (P.vertex_subset_carrier v hw))

/-- The requested attribution theorem: every atom meeting the disk of a
completely restored vertex belongs to the same fixed combinatorial region. -/
theorem restored_vertex_disk_in_region (hG : G.vertices = usedMarks G Finset.univ)
    (Q : Finset E) (r : Finset (Budget.Atom E F)) (hr : P.ribbon.IsRegion Q r)
    (v : G.Vertex) (hv : v.1 ∉ usedMarks G Q) (hvr : Budget.Atom.mark v.1 ∈ r) :
    Set.range (N.vertexDisk v) ⊆ P.realize r := by
  have edge_mem {e : E} (he : v.1 ∈ P.ribbon.ends e) : Budget.Atom.edge e ∈ r := by
    have he' : v.1 ∈ (G.arc e).ends := by simpa only [ribbon_ends] using he
    exact hr.2.2 _ hvr _ ((P.ribbon.mem_active_edge Q e).mpr
      (RegularNeighborhood.incident_deleted hv he'))
      (Or.inl he)
  intro x hx
  have hxs := N.restored_vertex_disk_subset Q v hv hx
  rw [← P.active_carriers_cover hG Q] at hxs
  obtain ⟨a, ha, hxa⟩ := FinitePartition.mem_support.mp hxs
  refine FinitePartition.mem_support.mpr ⟨a, ?_, hxa⟩
  cases a with
  | mark w =>
      have hxe : x = mark w := hxa
      have he := P.mark_in_vertex_disk (hxe ▸ hx)
      exact he.symm ▸ hvr
  | edge e =>
      have he : v.1 ∈ (G.arc e).ends := by
        by_contra hn
        exact Set.disjoint_left.mp (N.arc_nonincident_disk e v hn) hxa.1 hx
      exact edge_mem (by simpa only [ribbon_ends] using he)
  | face f =>
      obtain ⟨e, he, hf⟩ := P.vertex_face_incident hG v f ⟨x, hxa.1, hx⟩
      exact hr.2.2 _ (edge_mem he) _ (P.ribbon.mem_active_face Q f) (Or.inl hf)

end Topo.ClassicalInputs.PlanarComplement
