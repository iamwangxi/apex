import Topo.RibbonComponentDictionary

/-! Reduction of the last openness obligation to a Q-independent local
face-incidence statement along open edges. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.RegularNeighborhood
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} (N : RegularNeighborhood G)

theorem band_not_vertex_interior (e : E) (t s : unitInterval) (v : G.Vertex) :
    N.band e (t, s) ∉ interior (Set.range (N.vertexDisk v)) := by
  let g : unitInterval → Space := fun q ↦ N.band e (q, s)
  have hg : Continuous g := (N.band_embedding e).continuous.comp
    (continuous_id.prodMk continuous_const)
  have hd : closure (Set.Ioo (0 : unitInterval) 1) = Set.univ := by
    rw [closure_Ioo (by norm_num : (0 : unitInterval) ≠ 1)]
    exact Set.eq_univ_of_forall fun q ↦ ⟨bot_le, le_top⟩
  have hxcl : g t ∈ closure (g '' Set.Ioo 0 1) :=
    hg.continuousOn.image_closure ⟨t, hd.symm ▸ Set.mem_univ t, rfl⟩
  have hsub : g '' Set.Ioo 0 1 ⊆ (interior (Set.range (N.vertexDisk v)))ᶜ := by
    rintro x ⟨q, hq, rfl⟩ hx
    exact N.band_interior_not_disk e q s hq v (interior_subset hx)
  exact closure_minimal hsub isOpen_interior.isClosed_compl hxcl

theorem band_not_marks (e : E) (t s : unitInterval) : N.band e (t, s) ∉ marks := by
  intro hm
  have hn : N.band e (t, s) ∈ N.carrier := by
    rw [N.union]
    exact Or.inr (Set.mem_iUnion.mpr ⟨e, ⟨(t, s), rfl⟩⟩)
  have hv : N.band e (t, s) ∈ G.vertexSet := N.marks_exact ▸ ⟨hn, hm⟩
  obtain ⟨v, hv, he⟩ := hv
  have hvi : mark v ∈ interior (Set.range (N.vertexDisk ⟨v, hv⟩)) := by
    rw [← N.vertex_inside]
    exact ⟨discCenter, by simp [discInside, discCenter], N.vertex_center _⟩
  exact N.band_not_vertex_interior e t s ⟨v, hv⟩ (he ▸ hvi)

theorem band_graph_iff (e : E) (t s : unitInterval) :
    N.band e (t, s) ∈ G.graph ↔ s = mid := by
  constructor
  · rintro (hx | ⟨v, _, he⟩)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      have hni : N.band e (t, s) ∉ ⋃ v, interior (Set.range (N.vertexDisk v)) := by
        intro h
        obtain ⟨v, hv⟩ := Set.mem_iUnion.mp h
        exact N.band_not_vertex_interior e t s v hv
      have hc : N.band e (t, s) ∈ Set.range (fun q ↦ N.band j (q, mid)) :=
        (N.core j) ▸ ⟨hj, hni⟩
      obtain ⟨q, hq⟩ := hc
      have hej : j = e := by
        by_contra hn
        exact Set.disjoint_left.mp (N.band_disjoint j e hn)
          ⟨(q, mid), rfl⟩ ⟨(t, s), hq.symm⟩
      subst j
      exact (congrArg Prod.snd ((N.band_embedding e).injective hq)).symm
    · exact False.elim (N.band_not_marks e t s ⟨v, he⟩)
  · rintro rfl
    have hc : N.band e (t, mid) ∈ (G.arc e).1 := by
      have h : N.band e (t, mid) ∈ Set.range (fun q ↦ N.band e (q, mid)) := ⟨t, rfl⟩
      rw [← N.core e] at h
      exact h.1
    exact Or.inl (Set.mem_iUnion.mpr ⟨e, hc⟩)

end Topo.ClassicalInputs.RegularNeighborhood

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

/-- The remaining geometric statement, with no Q or region-maximality
in its formulation: a face approaching an open edge has one of its two
fixed band-side labels. -/
def EdgeFaceIncidence : Prop :=
  ∀ (e : E) (f : F) (x : Space), x ∈ (G.arc e).interior →
    x ∈ closure (P.face f) → P.side (e, false) = f ∨ P.side (e, true) = f

theorem edge_neighborhood_of_point_incidence (hG : G.vertices = usedMarks G Finset.univ)
    (Q : Finset E) (r : Finset (Budget.Atom E F)) (hr : P.ribbon.IsRegion Q r)
    (e : E) (_he : e ∉ Q) (her : Budget.Atom.edge e ∈ r)
    (x : Space) (hx : x ∈ (G.arc e).interior)
    (H : ∀ f, x ∈ closure (P.face f) →
      P.side (e, false) = f ∨ P.side (e, true) = f) :
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      U ∩ (retainedGraph G Q)ᶜ ⊆ P.realize r := by
  let foreign := P.ribbon.active Q \ r
  let K := FinitePartition.support (fun a ↦ closure (P.atomCarrier a)) foreign
  have hK : IsClosed K := foreign.finite_toSet.isClosed_biUnion (fun _ _ ↦ isClosed_closure)
  have hxK : x ∉ K := by
    intro h
    obtain ⟨a, ha, hxa⟩ := FinitePartition.mem_support.mp h
    obtain ⟨haQ, har⟩ := Finset.mem_sdiff.mp ha
    apply har
    cases a with
    | mark v =>
        have he : x = mark v := by
          change x ∈ closure ({mark v} : Set Space) at hxa
          rwa [isClosed_singleton.closure_eq] at hxa
        exact False.elim (hx.2 ⟨v, he.symm⟩)
    | edge j =>
        have hxj : x ∈ (G.arc j).interior := by
          change x ∈ closure (G.arc j).interior at hxa
          rw [arc_closure_interior] at hxa
          exact ⟨hxa, hx.2⟩
        have hej : e = j := by
          by_contra hn
          exact Set.disjoint_left.mp (G.disjoint e j hn) hx hxj
        exact hej ▸ her
    | face f =>
        have hxf : x ∈ closure (P.face f) := closure_mono Set.diff_subset hxa
        exact hr.2.2 _ her _ (P.ribbon.mem_active_face Q f) (Or.inl (H f hxf))
  refine ⟨Kᶜ, hK.isOpen_compl, hxK, ?_⟩
  intro y hy
  have hys := hy.2
  rw [← P.active_carriers_cover hG Q] at hys
  obtain ⟨a, ha, hya⟩ := FinitePartition.mem_support.mp hys
  have har : a ∈ r := by
    by_contra hn
    exact hy.1 (FinitePartition.mem_support.mpr
      ⟨a, Finset.mem_sdiff.mpr ⟨ha, hn⟩, subset_closure hya⟩)
  exact FinitePartition.mem_support.mpr ⟨a, har, hya⟩

theorem edge_neighborhood_of_incidence (hG : G.vertices = usedMarks G Finset.univ)
    (H : P.EdgeFaceIncidence)
    (Q : Finset E) (r : Finset (Budget.Atom E F)) (hr : P.ribbon.IsRegion Q r)
    (e : E) (he : e ∉ Q) (her : Budget.Atom.edge e ∈ r)
    (x : Space) (hx : x ∈ (G.arc e).interior) :
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      U ∩ (retainedGraph G Q)ᶜ ⊆ P.realize r :=
  P.edge_neighborhood_of_point_incidence hG Q r hr e he her x hx (fun f ↦ H e f x hx)

def localObligationsOfIncidence (hG : G.vertices = usedMarks G Finset.univ)
    (H : P.EdgeFaceIncidence) : P.ComponentLocalObligations where
  edge_neighborhood := P.edge_neighborhood_of_incidence hG H

theorem band_subset_region {Q : Finset E} {r : Finset (Budget.Atom E F)}
    (hr : P.ribbon.IsRegion Q r) {e : E} (her : Budget.Atom.edge e ∈ r) :
    Set.range (N.band e) ⊆ P.realize r := by
  rintro x ⟨⟨t, s⟩, rfl⟩
  have hm := N.band_not_marks e t s
  by_cases hg : N.band e (t, s) ∈ G.graph
  · have hs := (N.band_graph_iff e t s).mp hg
    subst s
    have hc : N.band e (t, mid) ∈ (G.arc e).1 := by
      have h : N.band e (t, mid) ∈ Set.range (fun q ↦ N.band e (q, mid)) := ⟨t, rfl⟩
      rw [← N.core e] at h
      exact h.1
    exact FinitePartition.mem_support.mpr ⟨.edge e, her, hc, hm⟩
  · obtain ⟨f, hf⟩ := P.face_exists hg
    have hlabel := P.band_face_label e f ⟨(t, s), rfl⟩ hf
    have hfr := hr.2.2 _ her _ (P.ribbon.mem_active_face Q f) (Or.inl hlabel)
    exact FinitePartition.mem_support.mpr ⟨.face f, hfr, hf, hm⟩

theorem edge_neighborhood_in_restored_disk
    (hG : G.vertices = usedMarks G Finset.univ)
    (Q : Finset E) (r : Finset (Budget.Atom E F)) (hr : P.ribbon.IsRegion Q r)
    (v : G.Vertex) (hv : v.1 ∉ usedMarks G Q) (hvr : Budget.Atom.mark v.1 ∈ r)
    {x : Space} (hx : x ∈ interior (Set.range (N.vertexDisk v))) :
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      U ∩ (retainedGraph G Q)ᶜ ⊆ P.realize r :=
  ⟨interior (Set.range (N.vertexDisk v)), isOpen_interior, hx,
    fun _ hy ↦ P.restored_vertex_disk_in_region hG Q r hr v hv hvr (interior_subset hy.1)⟩

/-- The remaining incidence assertion already holds outside all vertex
disks. At such a graph point the finite closed cover supplies a genuine
open neighborhood contained in its unique band. -/
theorem edge_face_incidence_outside_disks (e : E) (f : F) {x : Space}
    (hx : x ∈ (G.arc e).interior)
    (hd : ∀ v, x ∉ Set.range (N.vertexDisk v)) (hf : x ∈ closure (P.face f)) :
    P.side (e, false) = f ∨ P.side (e, true) = f := by
  have hni : x ∉ ⋃ v, interior (Set.range (N.vertexDisk v)) := by
    intro h
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp h
    exact hd v (interior_subset hv)
  have hcore : x ∈ Set.range (fun t ↦ N.band e (t, mid)) := (N.core e) ▸ ⟨hx.1, hni⟩
  have hband : x ∈ Set.range (N.band e) := by
    obtain ⟨t, ht⟩ := hcore
    exact ⟨(t, mid), ht⟩
  let K : Set Space := (⋃ v, Set.range (N.vertexDisk v)) ∪
    ⋃ j : {j : E // j ≠ e}, Set.range (N.band j.1)
  have hK : IsClosed K := (isClosed_iUnion_of_finite
    (fun v ↦ (N.vertex_embedding v).isClosed_range)).union
      (isClosed_iUnion_of_finite
        (fun j : {j : E // j ≠ e} ↦ (N.band_embedding j.1).isClosed_range))
  have hxK : x ∉ K := by
    rintro (h | h)
    · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp h
      exact hd v hv
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      exact Set.disjoint_left.mp (N.band_disjoint j.1 e j.2) hj hband
  let U := interior N.carrier ∩ Kᶜ
  have hU : IsOpen U := isOpen_interior.inter hK.isOpen_compl
  have hxU : x ∈ U := ⟨N.graph_inside (Or.inl (Set.mem_iUnion.mpr ⟨e, hx.1⟩)), hxK⟩
  have hUb : U ⊆ Set.range (N.band e) := by
    intro y hy
    have hn := interior_subset hy.1
    rw [N.union] at hn
    rcases hn with hv | hb
    · exact False.elim (hy.2 (Or.inl hv))
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
      by_cases hje : j = e
      · exact hje ▸ hj
      · exact False.elim (hy.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, hje⟩, hj⟩)))
  obtain ⟨y, hyU, hyf⟩ := mem_closure_iff.mp hf U hU hxU
  exact P.band_face_label e f (hUb hyU) hyf

/-- This also handles points on the boundary of a restored disk: use the
disk together with all its incident (deleted) bands as a neighborhood. -/
theorem restored_disk_neighborhood (hG : G.vertices = usedMarks G Finset.univ)
    (Q : Finset E) (r : Finset (Budget.Atom E F)) (hr : P.ribbon.IsRegion Q r)
    (v : G.Vertex) (hv : v.1 ∉ usedMarks G Q) (hvr : Budget.Atom.mark v.1 ∈ r)
    {x : Space} (hx : x ∈ Set.range (N.vertexDisk v)) (hxg : x ∈ G.graph) :
    ∃ U : Set Space, IsOpen U ∧ x ∈ U ∧
      U ∩ (retainedGraph G Q)ᶜ ⊆ P.realize r := by
  have edge_mem {e : E} (he : v.1 ∈ P.ribbon.ends e) : Budget.Atom.edge e ∈ r := by
    have he' : v.1 ∈ (G.arc e).ends := by simpa only [ribbon_ends] using he
    exact hr.2.2 _ hvr _ ((P.ribbon.mem_active_edge Q e).mpr
      (RegularNeighborhood.incident_deleted hv he')) (Or.inl he)
  let K : Set Space := (⋃ w : {w : G.Vertex // w ≠ v}, Set.range (N.vertexDisk w.1)) ∪
    ⋃ j : {j : E // v.1 ∉ P.ribbon.ends j}, Set.range (N.band j.1)
  have hK : IsClosed K := (isClosed_iUnion_of_finite
    (fun w : {w : G.Vertex // w ≠ v} ↦ (N.vertex_embedding w.1).isClosed_range)).union
      (isClosed_iUnion_of_finite
        (fun j : {j : E // v.1 ∉ P.ribbon.ends j} ↦ (N.band_embedding j.1).isClosed_range))
  have hxK : x ∉ K := by
    rintro (h | h)
    · obtain ⟨w, hw⟩ := Set.mem_iUnion.mp h
      exact Set.disjoint_left.mp (N.vertex_disjoint w.1 v w.2) hw hx
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      exact Set.disjoint_left.mp (N.band_nonincident_disk j.1 v
        (by simpa only [ribbon_ends] using j.2)) hj hx
  let U := interior N.carrier ∩ Kᶜ
  have hU : IsOpen U := isOpen_interior.inter hK.isOpen_compl
  have hsub : U ⊆ P.realize r := by
    intro y hy
    have hn := interior_subset hy.1
    rw [N.union] at hn
    rcases hn with hw | hj
    · obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hw
      by_cases he : w = v
      · exact P.restored_vertex_disk_in_region hG Q r hr v hv hvr (he ▸ hw)
      · exact False.elim (hy.2 (Or.inl (Set.mem_iUnion.mpr ⟨⟨w, he⟩, hw⟩)))
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hj
      by_cases he : v.1 ∈ P.ribbon.ends j
      · exact P.band_subset_region hr (edge_mem he) hj
      · exact False.elim (hy.2 (Or.inr (Set.mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)))
  exact ⟨U, hU, ⟨N.graph_inside hxg, hxK⟩, fun _ hy ↦ hsub hy.1⟩

/-- A strictly smaller sufficient obligation: only deleted open edges in
disks of vertices still used by Q require a local side-incidence proof. -/
def RetainedDiskEdgeFaceIncidence : Prop :=
  ∀ (Q : Finset E) (e : E), e ∉ Q → ∀ v : G.Vertex, v.1 ∈ usedMarks G Q →
    ∀ (x : Space), x ∈ (G.arc e).interior → x ∈ Set.range (N.vertexDisk v) →
      ∀ f, x ∈ closure (P.face f) → P.side (e, false) = f ∨ P.side (e, true) = f

theorem localObligationsOfRetainedDiskIncidence
    (hG : G.vertices = usedMarks G Finset.univ)
    (H : P.RetainedDiskEdgeFaceIncidence) : P.ComponentLocalObligations := by
  constructor
  intro Q r hr e he her x hx
  by_cases hd : ∃ v : G.Vertex, x ∈ Set.range (N.vertexDisk v)
  · obtain ⟨v, hvx⟩ := hd
    by_cases hv : v.1 ∈ usedMarks G Q
    · exact P.edge_neighborhood_of_point_incidence hG Q r hr e he her x hx
        (H Q e he v hv x hx hvx)
    · have hve : v.1 ∈ (G.arc e).ends := by
        by_contra hn
        exact Set.disjoint_left.mp (N.arc_nonincident_disk e v hn) hx.1 hvx
      have hvr : Budget.Atom.mark v.1 ∈ r := hr.2.2 _ her _
        ((P.ribbon.mem_active_mark Q v.1).mpr (by simpa only [ribbon_used] using hv))
        (Or.inr (by change v.1 ∈ P.ribbon.ends e; simpa only [ribbon_ends] using hve))
      exact P.restored_disk_neighborhood hG Q r hr v hv hvr hvx
        (Or.inl (Set.mem_iUnion.mpr ⟨e, hx.1⟩))
  · exact P.edge_neighborhood_of_point_incidence hG Q r hr e he her x hx
      (fun f hf ↦ P.edge_face_incidence_outside_disks e f hx
        (fun v hv ↦ hd ⟨v, hv⟩) hf)

end Topo.ClassicalInputs.PlanarComplement
