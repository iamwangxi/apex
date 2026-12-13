import Topo.RibbonLoopPiece

/-! The finite part of the two-loop boundary normalization: three compact
pieces and a mixed boundary walk using exactly two distinct darts. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] (P : PlanarComplement N F)

include P in
theorem legal_two_loop_face_count (hV : G.vertices.card = 1)
    (hE : Fintype.card E = 2) (hc : IsConnected G.graph) : Fintype.card F = 3 := by
  have he := P.euler
  have hb := P.connected_graph_disks hc
  simp only [hV, hE, hb] at he
  simp at he
  omega

theorem legal_walk_card_le_two (hG : G.vertices = usedMarks G Finset.univ)
    (hV : G.vertices.card = 1) (hE : Fintype.card E = 2) (hc : IsConnected G.graph)
    (b : Σ f, Fin (P.boundaryCount f)) : (P.walk b).card ≤ 2 := by
  let B := Σ f, Fin (P.boundaryCount f)
  have hb := P.connected_graph_disks hc
  have hF := P.legal_two_loop_face_count hV hE hc
  have hB : Fintype.card B = 3 := by
    simp [B, Fintype.card_sigma, hb, hF]
  have hcover : Finset.univ.biUnion P.walk = Finset.univ := by
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    have hd : d ∈ ⋃ c, (P.walk c : Set (E × Bool)) :=
      P.walks_cover.symm ▸ Set.mem_univ d
    exact Set.mem_iUnion.mp hd
  have hdis : ((Finset.univ : Finset B) : Set B).PairwiseDisjoint P.walk :=
    fun c _ d _ hcd ↦ P.walks_disjoint c d hcd
  have hsum : ∑ c : B, (P.walk c).card = 4 := by
    rw [← Finset.card_biUnion hdis, hcover, Finset.card_univ]
    simp [hE]
  have hone : 2 ≤ ∑ c ∈ (Finset.univ : Finset B).erase b, (P.walk c).card := by
    have hle : ∑ _c ∈ (Finset.univ : Finset B).erase b, 1 ≤
        ∑ c ∈ (Finset.univ : Finset B).erase b, (P.walk c).card := by
      apply Finset.sum_le_sum
      intro c _hc
      exact Nat.succ_le_of_lt (Finset.card_pos.mpr (P.walk_nonempty hG c))
    simpa [hB] using hle
  have hs : (∑ c ∈ (Finset.univ : Finset B).erase b, (P.walk c).card) +
      (P.walk b).card = 4 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ b)]
    exact hsum
  omega

/-- Once each of the two edge sides is incident to the same compact piece,
the circuit has exactly those two darts; no other core edge occurs. -/
theorem legal_mixed_walk_eq_pair (hG : G.vertices = usedMarks G Finset.univ)
    (hV : G.vertices.card = 1) (hE : Fintype.card E = 2) (hc : IsConnected G.graph)
    (b : Σ f, Fin (P.boundaryCount f)) {d d' : E × Bool}
    (hne : d ≠ d') (hd : d ∈ P.walk b) (hd' : d' ∈ P.walk b) :
    P.walk b = {d, d'} := by
  have hsub : {d, d'} ⊆ P.walk b := by
    intro c hcm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcm
    exact hcm.elim (fun he ↦ he ▸ hd) (fun he ↦ he ▸ hd')
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  simpa [Finset.card_pair hne] using P.legal_walk_card_le_two hG hV hE hc b

end Topo.ClassicalInputs.PlanarComplement

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E]

/-- The finite walk hypotheses above are instantiated for an ACTUAL pair
of different loops at one basepoint, using only C1/C1r/C3. -/
theorem legal_loop_pair_certificate_shape
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood) (c3 : PlanarComplementTheorem)
    (G : ArcSystem E) (e f : E) (hef : e ≠ f) (he : (G.arc e).Loop)
    (hends : (G.arc e).ends = (G.arc f).ends) :
    ∃ D : Certificate (restrict G {e, f}), D.faceCount = 3 ∧
      (∀ j, D.complement.boundaryCount j = 1) ∧
      ∀ b : Σ j, Fin (D.complement.boundaryCount j), (D.complement.walk b).card ≤ 2 := by
  obtain ⟨D⟩ := certificate_exists c1 c1r c3 (restrict G {e, f})
  obtain ⟨a⟩ := (G.arc e).loop_iff_circle.mp he
  have heends : (G.arc e).ends = {a.base} := a.endpoints
  have hfends : (G.arc f).ends = {a.base} := hends.symm.trans a.endpoints
  have hused : usedMarks (restrict G {e, f}) Finset.univ = usedMarks G {e, f} := by
    ext v
    simp [usedMarks, restrict]
  have hV : D.tamedSystem.vertices.card = 1 := by
    change (usedMarks (restrict G {e, f}) Finset.univ).card = 1
    rw [hused]
    simp [usedMarks, heends, hfends]
  have hE : Fintype.card {d : E // d ∈ ({e, f} : Finset E)} = 2 := by
    rw [Fintype.card_coe, Finset.card_pair hef]
  have hret : retainedGraph (restrict G {e, f}) Finset.univ = retainedGraph G {e, f} := by
    ext x
    simp [retainedGraph, restrict, usedMarks]
  have hconn : IsConnected D.tamedSystem.graph := by
    rw [D.tamed_graph, hret]
    exact (legal_same_ends_pair_connected G e f hends).image _
      (D.motion.slice 1).continuous.continuousOn
  have hF := D.complement.legal_two_loop_face_count hV hE hconn
  refine ⟨D, ?_, D.complement.connected_graph_disks hconn, ?_⟩
  · simpa only [Fintype.card_fin] using hF
  · exact D.complement.legal_walk_card_le_two D.tamed_tight hV hE hconn

end Topo.RealRibbon
