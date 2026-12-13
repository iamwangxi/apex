import Topo.SimpleGraphRegionDegree
import Topo.FinitePLSupports

/-! Every simple four-vertex complete arc subsystem has triangular regions. -/

noncomputable section
open Set Topology

namespace Topo.CompleteFourArcRegions
open MarkedSphere ClassicalInputs RealRibbon SimpleGraphRegionDegree
attribute [local instance] Classical.propDecidable

variable {E : Type} [Fintype E] (G : ArcSystem E) (T : Finset Mark)

def internalEdges : Finset E := Finset.univ.filter (fun e ↦ (G.arc e).ends ⊆ T)

theorem complete_internal_edge_card
    (hT : T.card = 4) (hl : ∀ e, ¬ (G.arc e).Loop)
    (hi : Function.Injective (fun e ↦ (G.arc e).ends))
    (hp : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∃ e, (G.arc e).ends = {p, q}) :
    (internalEdges G T).card = 6 := by
  have hcard (e : E) : (G.arc e).ends.card = 2 := by
    have he := (G.arc e).ends_card
    have hn := hl e
    change ¬ (G.arc e).ends.card = 1 at hn
    omega
  let φ : {e : E // e ∈ internalEdges G T} → {r : Finset Mark // r ∈ T.powersetCard 2} :=
    fun e ↦ ⟨(G.arc e.1).ends, Finset.mem_powersetCard.mpr
      ⟨(Finset.mem_filter.mp e.2).2, hcard e.1⟩⟩
  have hinj : Function.Injective φ := by
    intro e f hef
    apply Subtype.ext
    exact hi (congrArg Subtype.val hef)
  have hsurj : Function.Surjective φ := by
    intro r
    have hr := Finset.mem_powersetCard.mp r.2
    obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp hr.2
    have hpT : p ∈ T := hr.1 (by rw [heq]; simp)
    have hqT : q ∈ T := hr.1 (by rw [heq]; simp)
    obtain ⟨e, he⟩ := hp p hpT q hqT hpq
    have heT : e ∈ internalEdges G T := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [he, ← heq]; exact hr.1⟩
    exact ⟨⟨e, heT⟩, Subtype.ext (he.trans heq.symm)⟩
  have h := Fintype.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)
  simp only [Fintype.card_coe, Finset.card_powersetCard, hT] at h
  exact h

theorem complete_internal_used
    (hT : T.card = 4)
    (hp : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∃ e, (G.arc e).ends = {p, q}) :
    usedMarks G (internalEdges G T) = T := by
  apply Finset.Subset.antisymm
  · intro p hp'
    obtain ⟨e, he, hpe⟩ := Finset.mem_biUnion.mp hp'
    exact (Finset.mem_filter.mp he).2 hpe
  · intro p hpT
    obtain ⟨q, hqT, hqp⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) p
    obtain ⟨e, he⟩ := hp p hpT q hqT (Ne.symm hqp)
    apply Finset.mem_biUnion.mpr
    refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [he]
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hpT, hqT⟩
    · rw [he]
      simp

theorem complete_four_certificate
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (hT : T.card = 4) (hl : ∀ e, ¬ (G.arc e).Loop)
    (hi : Function.Injective (fun e ↦ (G.arc e).ends))
    (hp : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∃ e, (G.arc e).ends = {p, q}) :
    ∃ C : Certificate (restrict G (internalEdges G T)),
      C.tamedSystem.vertices = T ∧
        ∀ f : Fin C.faceCount, C.complement.boundaryCount f = 1 ∧
          (ArcFaceSmallRegions.faceDarts C.complement f).card = 3 ∧
          (frontierMarks C.complement f).card ≤ 3 := by
  let Q := internalEdges G T
  obtain ⟨C, hPL⟩ := certificate_with_PL_exists c1 c1r c3 (restrict G Q)
  have hV : C.tamedSystem.vertices = T := by
    change usedMarks (restrict G Q) Finset.univ = T
    have he : usedMarks (restrict G Q) Finset.univ = usedMarks G Q := by
      ext p
      simp [usedMarks, RealRibbon.restrict]
    rw [he]
    exact complete_internal_used G T hT hp
  have hE : Fintype.card {e : E // e ∈ Q} = 6 := by
    simpa only [Fintype.card_coe] using complete_internal_edge_card G T hT hl hi hp
  have hEnds (e : {e : E // e ∈ Q}) : C.complement.ribbon.ends e = (G.arc e.1).ends :=
    C.model_ends e
  have hloop (e : {e : E // e ∈ Q}) : ¬ C.complement.ribbon.Loop e := by
    intro he
    have hc : (C.complement.ribbon.ends e).card = 1 := by
      rw [Budget.Map.ends, he]
      simp
    rw [hEnds] at hc
    exact hl e.1 hc
  have hinj : Function.Injective C.complement.ribbon.ends := by
    intro e f hef
    apply Subtype.ext
    exact hi (by simpa only [hEnds] using hef)
  have hfaces := simple_equality_triangle_regions C.complement C.tamed_tight
    (by omega) hloop hinj (by rw [hE, hV, hT])
  refine ⟨C, hV, ?_⟩
  intro f
  refine ⟨(hfaces f).1, (hfaces f).2, ?_⟩
  have hb := frontier_marks_le_darts C.complement C.tamed_tight
    (Topo.OpenEdgeFlatness.openEdgeLocalFlatness _ C.tamedSystem hPL) f
  simpa only [(hfaces f).2] using hb

/-- Four pairwise joined boundary labels cannot all lie on the closure of
one open region disjoint from the graph: the K4 subsystem has only triangles. -/
theorem no_four_cofacial
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (hT : T.card = 4) (hl : ∀ e, ¬ (G.arc e).Loop)
    (hi : Function.Injective (fun e ↦ (G.arc e).ends))
    (hp : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → ∃ e, (G.arc e).ends = {p, q})
    {U : Set Space} (hc : IsConnected U) (hUG : U ⊆ G.graphᶜ)
    (hTU : ∀ p ∈ T, mark p ∈ closure U) : False := by
  let Q := internalEdges G T
  let H := RealRibbon.restrict G Q
  obtain ⟨C, hV, hfaces⟩ := complete_four_certificate G T c1 c1r c3 hT hl hi hp
  have hret : retainedGraph H Finset.univ ⊆ G.graph := by
    rw [retainedGraph_eq_arcs]
    rintro x hx
    obtain ⟨e, _, he⟩ := Set.mem_iUnion₂.mp hx
    exact Or.inl (Set.mem_iUnion.mpr ⟨e.1, he⟩)
  have hsub : U ⊆ (retainedGraph H Finset.univ)ᶜ := fun x hx hh ↦ hUG hx (hret hh)
  obtain ⟨x, hx⟩ := hc.nonempty
  have hxC := hsub hx
  rw [← C.faces_cover] at hxC
  obtain ⟨g, hxg⟩ := Set.mem_iUnion.mp hxC
  have hUC : U ⊆ C.face g := by
    have h := hc.isPreconnected.subset_connectedComponentIn hx hsub
    rwa [C.component g hxg] at h
  have hUsed : usedMarks H Finset.univ = T := hV
  have hPi : C.motion.slice 1 '' C.face g = C.complement.face g := by
    change C.motion.slice 1 '' (C.motion.slice 1 ⁻¹' C.complement.face g) = _
    exact Set.image_preimage_eq _ (C.motion.slice 1).surjective
  have hfront := (C.motion.slice 1).image_frontier (C.face g)
  rw [hPi] at hfront
  have hsubset : T ⊆ frontierMarks C.complement g := by
    intro p hpT
    have hpc : mark p ∈ closure (C.face g) := closure_mono hUC (hTU p hpT)
    have hpgraph : mark p ∈ retainedGraph H Finset.univ :=
      (mark_mem_retainedGraph H Finset.univ p).mpr (hUsed.symm ▸ hpT)
    have hpnot : mark p ∉ C.face g := fun hh ↦ C.face_subset g hh hpgraph
    have hpf : mark p ∈ frontier (C.face g) := by
      rw [frontier, (C.face_open g).interior_eq]
      exact ⟨hpc, hpnot⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hfront]
    exact ⟨mark p, hpf, C.motion.fixed 1 _ (Set.mem_range_self p)⟩
  have hbound := (Finset.card_le_card hsubset).trans (hfaces g).2.2
  omega

end Topo.CompleteFourArcRegions
