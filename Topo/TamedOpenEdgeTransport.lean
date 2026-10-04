import Topo.RealLegal

/-! Transport local sides so that RealRibbonLegality's chosen Legal certificate can be used
directly, without choosing a different model or requiring stored PL evidence. -/

noncomputable section
open Set Topology

namespace Topo.ClassicalInputs
open MarkedSphere

theorem ArcSystem.map_graph_under_mark_fixing {E : Type} [Fintype E]
    (G : ArcSystem E) (h : FixedHomeomorph) :
    (G.map h).graph = h.1 '' G.graph := by
  simp only [ArcSystem.graph, ArcSystem.map, Arc.map, ArcSystem.vertexSet,
    Set.image_union, Set.image_iUnion]
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨mark v, ⟨v, hv, rfl⟩, h.2 v⟩
  · rintro ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, (h.2 v).symm⟩

theorem ArcSystem.flat_of_mark_fixing_map {E : Type} [Fintype E]
    (G : ArcSystem E) (h : FixedHomeomorph)
    (H : (G.map h).OpenEdgeLocalFlatness) : G.OpenEdgeLocalFlatness := by
  intro e x hx
  have hmx : h.1 x ∈ ((G.map h).arc e).interior := by
    rw [ArcSystem.map, ← Arc.map_interior]
    exact Set.mem_image_of_mem _ hx
  obtain ⟨L⟩ := H e (h.1 x) hmx
  have hg : h.1 ⁻¹' (G.map h).graph = G.graph := by
    rw [G.map_graph_under_mark_fixing h, h.1.injective.preimage_image]
  refine ⟨{
    neighborhood := h.1 ⁻¹' L.neighborhood
    open_neighborhood := L.open_neighborhood.preimage h.1.continuous
    mem_neighborhood := L.mem_neighborhood
    flank := fun b ↦ h.1 ⁻¹' L.flank b
    flank_preconnected := fun b ↦ h.1.isPreconnected_preimage.mpr (L.flank_preconnected b)
    flank_subset := ?_
    cover := ?_
    axis_closure := ?_ }⟩
  · intro b y hy
    have hh := L.flank_subset b hy
    exact ⟨hh.1, fun hyG ↦ hh.2 (by rw [← hg] at hyG; exact hyG)⟩
  · intro y hy
    exact L.cover ⟨hy.1, fun hyG ↦ hy.2 (by rw [← hg]; exact hyG)⟩
  · intro y hy hyL b
    rw [← h.1.preimage_closure]
    apply L.axis_closure (h.1 y) _ hyL b
    rw [ArcSystem.map, ← Arc.map_interior]
    exact Set.mem_image_of_mem _ hy

/-- C1 and C1e give local sides for any actual finite arc system, by transport. -/
theorem flat_of_tameness_and_local_flatness (c1 : RelativeTameness)
    (c1e : OpenEdgeLocalFlatnessTheorem) {E : Type} [Fintype E]
    (G : ArcSystem E) : G.OpenEdgeLocalFlatness := by
  obtain ⟨H, hPL⟩ := c1 E G
  exact G.flat_of_mark_fixing_map (isotopySlice H 1) (c1e E _ hPL)

end Topo.ClassicalInputs
