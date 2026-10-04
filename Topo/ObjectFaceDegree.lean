import Topo.RibbonFrontier

/-! Euler and degree calculation for a two-vertex parallel-edge graph.
The degree-two and distinct-edge conclusions are proved here. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E]

theorem tight_graph_eq_arcs (G : ArcSystem E)
    (hG : G.vertices = usedMarks G Finset.univ) : G.graph = ⋃ e, (G.arc e).1 := by
  have he : G.graph = retainedGraph G Finset.univ := by
    simp only [ArcSystem.graph, ArcSystem.vertexSet, retainedGraph, hG]
    simp
  rw [he, retainedGraph_eq_arcs]
  simp

theorem common_endpoint_connected (G : ArcSystem E) [Nonempty E]
    (hG : G.vertices = usedMarks G Finset.univ) (v : Mark)
    (hv : ∀ e, v ∈ (G.arc e).ends) : IsConnected G.graph := by
  rw [tight_graph_eq_arcs G hG]
  refine ⟨⟨mark v, Set.mem_iUnion.mpr
    ⟨Classical.arbitrary E, (mem_endpoints _ _).mp (hv _)⟩⟩, ?_⟩
  apply isPreconnected_iUnion
  · exact ⟨mark v, Set.mem_iInter.mpr (fun e ↦ (mem_endpoints _ _).mp (hv e))⟩
  · exact fun e ↦ (arc_connected (G.arc e)).isPreconnected

end Topo.RealRibbon

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

include P in
theorem two_vertex_face_count (hc : IsConnected G.graph) (hv : G.vertices.card = 2) :
    Fintype.card F = Fintype.card E := by
  have he := P.euler
  simp_rw [P.connected_graph_disks hc] at he
  rw [hv] at he
  simp only [Int.reduceSub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at he
  omega

theorem two_vertex_walk_card (hG : G.vertices = usedMarks G Finset.univ)
    (hc : IsConnected G.graph) (hv : G.vertices.card = 2)
    (hl : ∀ e, ¬ (G.arc e).Loop) (b : Σ f, Fin (P.boundaryCount f)) :
    (P.walk b).card = 2 := by
  have hb := P.connected_graph_disks hc
  have hfaces := P.two_vertex_face_count hc hv
  have hsum : (∑ b : Σ f, Fin (P.boundaryCount f), (2 : ℕ)) =
      ∑ b : Σ f, Fin (P.boundaryCount f), (P.walk b).card := by
    rw [P.sum_walk_card]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_fin,
      hb, Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Fintype.card_prod,
      Fintype.card_bool, hfaces]
  exact ((Finset.sum_eq_sum_iff_of_le (fun b _ ↦ P.walk_card_two hG hl b)).mp
    hsum b (Finset.mem_univ _)).symm

theorem rotation_ne_self_of_other (d d' : E × Bool) (hne : d ≠ d')
    (ho : P.ribbon.origin d = P.ribbon.origin d') : P.rotation d ≠ d := by
  intro h
  have hp : ∀ n : ℕ, (P.rotation ^ n) d = d := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [pow_succ', Equiv.Perm.mul_apply, ih, h]
  obtain ⟨n, _, hn⟩ := P.ribbon_vertex_cycle d d' ho
  exact hne ((hp n).symm.trans hn)

theorem parallel_no_backtrack (hm : 2 ≤ Fintype.card E)
    (hall : ∀ e f, (G.arc e).ends = (G.arc f).ends) (d : E × Bool)
    (hl : ∀ e, ¬ (G.arc e).Loop) : (P.ribbon.facePerm d).1 ≠ d.1 := by
  intro he
  have hne := P.facePerm_ne_self hl d
  have hf : P.ribbon.facePerm d = Budget.Map.flip d := by
    rcases d with ⟨e, b⟩
    rcases hpd : P.ribbon.facePerm (e, b) with ⟨j, c⟩
    simp only [hpd] at he hne
    subst j
    cases b <;> cases c <;> simp_all [Budget.Map.flip]
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
    (show 1 < (Finset.univ : Finset E).card by simpa using (show 1 < Fintype.card E by omega))
  obtain ⟨j, hj⟩ : ∃ j : E, j ≠ d.1 := by
    by_cases h : a = d.1
    · exact ⟨b, fun h' ↦ hab (h.trans h'.symm)⟩
    · exact ⟨a, h⟩
  have ho : P.ribbon.origin (Budget.Map.flip d) ∈ P.ribbon.ends j := by
    rw [P.ribbon_ends, ← hall d.1 j, ← P.ribbon_ends]
    exact P.origin_mem_ends (Budget.Map.flip d)
  have hex : ∃ c : Bool,
      P.ribbon.origin (Budget.Map.flip d) = P.ribbon.origin (j, c) := by
    simp only [Budget.Map.ends, Finset.mem_insert, Finset.mem_singleton] at ho
    rcases ho with ho | ho
    · exact ⟨false, ho⟩
    · exact ⟨true, ho⟩
  obtain ⟨c, hc⟩ := hex
  apply P.rotation_ne_self_of_other (Budget.Map.flip d) (j, c)
    (fun h ↦ hj (congrArg Prod.fst h).symm) hc
  exact hf

theorem two_vertex_face_edges (hG : G.vertices = usedMarks G Finset.univ)
    (hc : IsConnected G.graph) (hv : G.vertices.card = 2)
    (hl : ∀ e, ¬ (G.arc e).Loop) (hm : 2 ≤ Fintype.card E)
    (hall : ∀ e f, (G.arc e).ends = (G.arc f).ends) (f : F) :
    ∃ e g : E, e ≠ g ∧ P.faceEdges f = {e, g} := by
  let b : Σ f, Fin (P.boundaryCount f) := ⟨f, ⟨0, by rw [P.connected_graph_disks hc]; decide⟩⟩
  obtain ⟨d, hd⟩ := P.walk_nonempty hG b
  have hp : P.ribbon.facePerm d ∈ P.walk b := by
    rw [P.walk_eq_orbit hd]
    exact pow_mem_orbit (Budget.Map.flip.trans P.rotation) d 1
  have hpair : P.walk b = {d, P.ribbon.facePerm d} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hd
      · exact Finset.mem_singleton.mp ha ▸ hp
    · rw [P.two_vertex_walk_card hG hc hv hl b, Finset.card_pair (P.facePerm_ne_self hl d).symm]
  have hedges : P.faceEdges f = (P.walk b).image Prod.fst := by
    ext e
    simp only [mem_faceEdges, Finset.mem_image]
    constructor
    · intro hs
      obtain ⟨c, hsc⟩ : ∃ c, P.side (e, c) = f := by
        rcases hs with h | h
        · exact ⟨false, h⟩
        · exact ⟨true, h⟩
      have hdb : P.dartBoundary (e, c) = b := by
        cases hdb : P.dartBoundary (e, c) with
        | mk g i =>
          change (P.dartBoundary (e, c)).1 = f at hsc
          rw [hdb] at hsc
          dsimp at hsc
          subst g
          apply congrArg (Sigma.mk f)
          apply Fin.ext
          have hi := i.isLt
          have hbc := P.connected_graph_disks hc f
          change i.val = 0
          omega
      exact ⟨(e, c), hdb ▸ P.mem_dartBoundary (e, c), rfl⟩
    · rintro ⟨⟨j, c⟩, h, rfl⟩
      have hs := P.side_of_mem_walk h
      cases c
      · exact Or.inl hs
      · exact Or.inr hs
  refine ⟨d.1, (P.ribbon.facePerm d).1,
    (P.parallel_no_backtrack hm hall d hl).symm, ?_⟩
  rw [hedges, hpair]
  simp

end Topo.ClassicalInputs.PlanarComplement
