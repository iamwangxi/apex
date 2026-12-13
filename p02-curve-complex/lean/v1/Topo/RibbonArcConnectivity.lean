import Topo.RibbonTransport
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Connectivity and density of the actual open-edge atoms. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs

theorem segment_interior_image {Z : Set Space} (w : SegmentWitness Z) :
    Z \ marks = w.param '' Set.Ioo (0 : unitInterval) 1 := by
  ext x
  constructor
  · rintro ⟨hx, hm⟩
    rw [← w.image] at hx
    obtain ⟨t, rfl⟩ := hx
    have h0 : t ≠ 0 := fun h ↦ hm ⟨w.first, h ▸ w.start.symm⟩
    have h1 : t ≠ 1 := fun h ↦ hm ⟨w.last, h ▸ w.finish.symm⟩
    exact ⟨t, ⟨lt_of_le_of_ne (by exact bot_le) (Ne.symm h0),
      lt_of_le_of_ne (by exact le_top) h1⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    constructor
    · simpa only [w.image] using (show w.param t ∈ Set.range w.param from ⟨t, rfl⟩)
    · exact w.avoids t (ne_of_gt ht.1) (ne_of_lt ht.2)

theorem circle_interior_image {Z : Set Space} (w : CircleWitness Z) :
    Z \ marks = w.param '' ({1} : Set Circle)ᶜ := by
  ext x
  constructor
  · rintro ⟨hx, hm⟩
    rw [← w.image] at hx
    obtain ⟨z, rfl⟩ := hx
    refine ⟨z, ?_, rfl⟩
    intro h
    have hz : z = 1 := h
    subst z
    exact hm ⟨w.base, w.based.symm⟩
  · rintro ⟨z, hz, rfl⟩
    constructor
    · simpa only [w.image] using (show w.param z ∈ Set.range w.param from ⟨z, rfl⟩)
    · exact w.avoids z hz

theorem arc_interior_connected (a : Arc) : IsConnected a.interior := by
  rcases a.2 with hs | hc
  · obtain ⟨w⟩ := hs
    rw [Arc.interior, segment_interior_image w]
    exact (isConnected_Ioo (by norm_num : (0 : unitInterval) < 1)).image _ w.continuous.continuousOn
  · obtain ⟨w⟩ := hc
    rw [Arc.interior, circle_interior_image w]
    exact (Circle.isPathConnected_compl_singleton 1).isConnected.image _ w.continuous.continuousOn

theorem circle_puncture_dense : closure (({1} : Set Circle)ᶜ) = Set.univ := by
  have hi : interior ({1} : Set Circle) = ∅ := by
    by_contra hn
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hn
    have hm : x ∈ ({1} : Set Circle) := interior_subset hx
    have hx1 : x = 1 := Set.mem_singleton_iff.mp hm
    have he : interior ({1} : Set Circle) = {1} :=
      Set.Subset.antisymm interior_subset
        (Set.singleton_subset_iff.mpr (hx1 ▸ hx))
    have ho : IsOpen ({1} : Set Circle) := he ▸ isOpen_interior
    have hu : ({1} : Set Circle) = Set.univ :=
      (show IsClopen ({1} : Set Circle) from ⟨isClosed_singleton, ho⟩).eq_univ ⟨1, rfl⟩
    have hm1 : (-1 : Circle) ∈ ({1} : Set Circle) := hu.symm ▸ Set.mem_univ (-1 : Circle)
    have hn1 : (-1 : Circle) = 1 := Set.mem_singleton_iff.mp hm1
    exact Circle.neg_ne_self 1 hn1
  rw [closure_compl, hi, Set.compl_empty]

theorem arc_closure_interior (a : Arc) : closure a.interior = a.1 := by
  rcases a.2 with hs | hc
  · obtain ⟨w⟩ := hs
    have hclosed : IsClosed a.1 := by simpa only [w.image] using w.isClosedEmbedding.isClosed_range
    apply Set.Subset.antisymm (closure_minimal Set.diff_subset hclosed)
    have hd : closure (Set.Ioo (0 : unitInterval) 1) = Set.univ := by
      rw [closure_Ioo (by norm_num : (0 : unitInterval) ≠ 1)]
      exact Set.eq_univ_of_forall fun t ↦ ⟨bot_le, le_top⟩
    have hh := w.continuous.continuousOn.image_closure (s := Set.Ioo (0 : unitInterval) 1)
    rw [hd, Set.image_univ, ← segment_interior_image w] at hh
    simpa only [w.image] using hh
  · obtain ⟨w⟩ := hc
    have hclosed : IsClosed a.1 := by simpa only [w.image] using w.isClosedEmbedding.isClosed_range
    apply Set.Subset.antisymm (closure_minimal Set.diff_subset hclosed)
    have hh := w.continuous.continuousOn.image_closure (s := ({1} : Set Circle)ᶜ)
    rw [circle_puncture_dense, Set.image_univ, ← circle_interior_image w] at hh
    simpa only [w.image] using hh

theorem restored_arc_interior_subset {E : Type} [Fintype E] (G : ArcSystem E)
    (Q : Finset E) {e : E} (he : e ∉ Q) : (G.arc e).interior ⊆ (retainedGraph G Q)ᶜ := by
  intro x hx
  rintro (hQ | ⟨v, _, hv⟩)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hQ
    obtain ⟨hjQ, hxj⟩ := Set.mem_iUnion.mp hj
    have hne : e ≠ j := fun h ↦ he (h.symm ▸ hjQ)
    exact Set.disjoint_left.mp (G.disjoint e j hne) hx ⟨hxj, hx.2⟩
  · exact hx.2 ⟨v, hv⟩

theorem restored_arc_one_component {E : Type} [Fintype E] (G : ArcSystem E)
    (Q : Finset E) {e : E} (he : e ∉ Q) :
    ∃ C : Components (retainedGraph G Q)ᶜ, (G.arc e).interior ⊆ C.1 := by
  have hc := arc_interior_connected (G.arc e)
  obtain ⟨x, hx⟩ := hc.nonempty
  have hs := restored_arc_interior_subset G Q he
  exact ⟨⟨connectedComponentIn (retainedGraph G Q)ᶜ x, x, hs hx, rfl⟩,
    hc.isPreconnected.subset_connectedComponentIn hx hs⟩

theorem component_closure_inter_source {S : Set Space} (C : Components S)
    {x : Space} (hx : x ∈ closure C.1) (hS : x ∈ S) : x ∈ C.1 := by
  obtain ⟨p, hp, hC⟩ := C.2
  have he : C.1 = Subtype.val '' connectedComponent (⟨p, hp⟩ : S) := by
    rw [← hC, connectedComponentIn_eq_image hp]
  rw [he] at hx ⊢
  have hc := (Topology.IsInducing.subtypeVal.isClosed_iff').mp
    (isClosed_connectedComponent (x := (⟨p, hp⟩ : S)))
  exact ⟨⟨x, hS⟩, hc ⟨x, hS⟩ hx, rfl⟩

/-- Restoring an endpoint cannot place it in a different real component from
an incident restored edge. This is a uniform-in-Q geometric adjacency lemma. -/
theorem restored_endpoint_same_component {E : Type} [Fintype E] (G : ArcSystem E)
    (Q : Finset E) (e : E) (C : Components (retainedGraph G Q)ᶜ)
    (hC : (G.arc e).interior ⊆ C.1) (v : Mark) (hv : v ∈ (G.arc e).ends)
    (hvQ : v ∉ usedMarks G Q) : mark v ∈ C.1 := by
  apply component_closure_inter_source C
  · apply closure_mono hC
    rw [arc_closure_interior]
    exact (mem_endpoints _ _).mp hv
  · exact fun h ↦ hvQ ((mark_mem_retainedGraph G Q v).mp h)

end Topo.RealRibbon
