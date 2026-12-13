import Topo.RealArcBudget
import Topo.ObjectFaceDegree

/-! A deliberately coarse uniform bound, obtained by Euler on homogeneous
endpoint families. No bound on the real complex is a theorem parameter. -/
noncomputable section
open Set Topology Classical
namespace Topo.ConditionalCurveContractibility
open MarkedSphere ClassicalInputs RealRibbon
attribute [local instance] Classical.propDecidable

namespace Homogeneous
variable {E : Type} [Fintype E] [Nonempty E]
  {G : ArcSystem E} (C : Certificate G)

theorem connected (hall : ∀ e f, (G.arc e).ends = (G.arc f).ends) :
    IsConnected C.tamedSystem.graph := by
  let e : E := Classical.arbitrary E
  obtain ⟨v, hv⟩ := C.model.ends_nonempty e
  rw [C.model_ends] at hv
  apply common_endpoint_connected C.tamedSystem C.tamed_tight v
  intro f
  change v ∈ ((G.arc f).map _).ends
  rw [Arc.map_ends, ← hall e f]
  exact hv

theorem used_eq (hall : ∀ e f, (G.arc e).ends = (G.arc f).ends)
    (Q : Finset E) (hq : Q.Nonempty) : C.model.used Q = C.model.used Finset.univ := by
  obtain ⟨e, he⟩ := hq
  have eqe (R : Finset E) (hr : e ∈ R) : C.model.used R = (G.arc e).ends := by
    ext v
    simp only [Budget.Map.mem_used, C.model_ends]
    constructor
    · rintro ⟨f, _, hv⟩
      simpa only [hall f e] using hv
    · intro hv
      exact ⟨e, hr, hv⟩
  exact (eqe Q he).trans (eqe Finset.univ (Finset.mem_univ _)).symm

theorem faceEdges_walk (hall : ∀ e f, (G.arc e).ends = (G.arc f).ends)
    (f : Fin C.faceCount) :
    ∃ b : Σ f, Fin (C.complement.boundaryCount f),
      b.1 = f ∧ C.complement.faceEdges f = (C.complement.walk b).image Prod.fst := by
  have hc := connected C hall
  let b : Σ f, Fin (C.complement.boundaryCount f) :=
    ⟨f, ⟨0, by rw [C.complement.connected_graph_disks hc]; decide⟩⟩
  refine ⟨b, rfl, ?_⟩
  ext e
  simp only [PlanarComplement.mem_faceEdges, Finset.mem_image]
  constructor
  · intro hs
    obtain ⟨c, hsc⟩ : ∃ c, C.complement.side (e, c) = f := by
      rcases hs with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    have hdb : C.complement.dartBoundary (e, c) = b := by
      cases hdb : C.complement.dartBoundary (e, c) with
      | mk g i =>
        change (C.complement.dartBoundary (e, c)).1 = f at hsc
        rw [hdb] at hsc
        dsimp at hsc
        subst g
        apply congrArg (Sigma.mk f)
        apply Fin.ext
        have hi := i.isLt
        have hbc := C.complement.connected_graph_disks hc f
        change i.val = 0
        omega
    exact ⟨(e, c), hdb ▸ C.complement.mem_dartBoundary (e, c), rfl⟩
  · rintro ⟨⟨j, c⟩, h, rfl⟩
    have hs := C.complement.side_of_mem_walk h
    cases c
    · exact Or.inl hs
    · exact Or.inr hs

theorem small_positive (hall : ∀ e f, (G.arc e).ends = (G.arc f).ends)
    (hm : 2 ≤ Fintype.card E) (hl : C.model.Legal)
    (f : Fin C.faceCount) (b : Σ f, Fin (C.complement.boundaryCount f))
    (hb : b.1 = f) (hed : C.complement.faceEdges f = (C.complement.walk b).image Prod.fst)
    (hsmall : (C.complement.walk b).card ≤ 2) :
    0 < Budget.Map.k (C.model.faceAtoms f) := by
  have hne : (C.complement.faceEdges f).Nonempty := by
    rw [hed]
    exact (C.complement.walk_nonempty C.tamed_tight b).image _
  have hcard : (C.complement.faceEdges f).card ≤ 2 :=
    (hed ▸ Finset.card_image_le).trans hsmall
  have hboundary : C.model.boundary Finset.univ (C.model.faceAtoms f) =
      C.complement.faceEdges f := by
    ext e
    simp only [Budget.Map.boundary, Finset.mem_filter, Finset.mem_univ, true_and,
      Budget.Map.face_mem_faceAtoms, PlanarComplement.mem_faceEdges]
    rfl
  have hr := C.model.faceAtoms_region f
  have cases : C.complement.faceEdges f = ∅ ∨
      (∃ e, C.complement.faceEdges f = {e}) ∨
      ∃ e g, C.complement.faceEdges f = {e, g} := by
    by_cases hz : (C.complement.faceEdges f).card = 0
    · exact Or.inl (Finset.card_eq_zero.mp hz)
    by_cases ho : (C.complement.faceEdges f).card = 1
    · exact Or.inr (Or.inl (Finset.card_eq_one.mp ho))
    obtain ⟨e, g, _, he⟩ := Finset.card_eq_two.mp
      (show (C.complement.faceEdges f).card = 2 by omega)
    exact Or.inr (Or.inr ⟨e, g, he⟩)
  rcases cases with hempty | ⟨e, he⟩ | ⟨e, g, he⟩
  · exact False.elim (by simpa only [hempty, Finset.not_nonempty_empty] using hne)
  · have hloop : C.model.Loop e := by
      by_contra hn
      have hlo : ∀ j, ¬ (C.tamedSystem.arc j).Loop := by
        intro j hj
        have hend : C.model.ends j = C.model.ends e := by simp only [C.model_ends, hall j e]
        have hcj : (C.model.ends j).card = 1 := by
          rw [C.model_ends]
          simpa only [Certificate.tamedSystem, ArcSystem.map, tight, Arc.Loop, Arc.map_ends] using hj
        rw [hend] at hcj
        have hce := C.model.ends_card hn
        omega
      obtain ⟨d, hd⟩ := C.complement.walk_nonempty C.tamed_tight b
      have hp : C.model.facePerm d ∈ C.complement.walk b := by
        rw [C.complement.walk_eq_orbit hd]
        exact pow_mem_orbit _ d 1
      have hde : d.1 = e := by
        have hmem : d.1 ∈ C.complement.faceEdges f := hed.symm ▸ Finset.mem_image_of_mem _ hd
        simpa only [he, Finset.mem_singleton] using hmem
      have hpe : (C.model.facePerm d).1 = e := by
        have hmem : (C.model.facePerm d).1 ∈ C.complement.faceEdges f :=
          hed.symm ▸ Finset.mem_image_of_mem _ hp
        simpa only [he, Finset.mem_singleton] using hmem
      have hsame : ∀ i j, (C.tamedSystem.arc i).ends = (C.tamedSystem.arc j).ends := by
        intro i j
        simpa only [Certificate.tamedSystem, ArcSystem.map, tight, Arc.map_ends] using hall i j
      exact C.complement.parallel_no_backtrack hm hsame d hlo (hpe.trans hde.symm)
    apply hl.1 e hloop
    apply C.model.restrict_region hr (Finset.subset_univ _) (used_eq C hall _ (by simp))
    rw [hboundary, he]
  · by_cases heg : e = g
    · subst g
      have hes : C.complement.faceEdges f = {e} := by simpa using he
      -- Reduce the repeated pair to the singleton branch without recursion.
      have hloop : C.model.Loop e := by
        by_contra hn
        have hlo : ∀ j, ¬ (C.tamedSystem.arc j).Loop := by
          intro j hj
          have hcj : (G.arc j).ends.card = 1 := by simpa only [Certificate.tamedSystem, ArcSystem.map, tight, Arc.Loop, Arc.map_ends] using hj
          have hce := C.model.ends_card hn
          rw [C.model_ends, ← hall j e] at hce
          omega
        obtain ⟨d, hd⟩ := C.complement.walk_nonempty C.tamed_tight b
        have hp : C.model.facePerm d ∈ C.complement.walk b := by
          rw [C.complement.walk_eq_orbit hd]; exact pow_mem_orbit _ d 1
        have hd1 : d.1 = e := by
          have h := hed.symm ▸ Finset.mem_image_of_mem Prod.fst hd
          simpa only [hes, Finset.mem_singleton] using h
        have hp1 : (C.model.facePerm d).1 = e := by
          have h := hed.symm ▸ Finset.mem_image_of_mem Prod.fst hp
          simpa only [hes, Finset.mem_singleton] using h
        have hsame : ∀ i j, (C.tamedSystem.arc i).ends = (C.tamedSystem.arc j).ends := by
          intro i j; simpa only [Certificate.tamedSystem, ArcSystem.map, tight, Arc.map_ends] using hall i j
        exact C.complement.parallel_no_backtrack hm hsame d hlo (hp1.trans hd1.symm)
      apply hl.1 e hloop
      apply C.model.restrict_region hr (Finset.subset_univ _) (used_eq C hall _ (by simp))
      rw [hboundary, hes]
    · have hrg : C.model.IsRegion {e, g} (C.model.faceAtoms f) :=
        C.model.restrict_region hr (Finset.subset_univ _) (used_eq C hall _ (by simp))
          (by rw [hboundary, he])
      apply hl.2 e g heg (by simp only [C.model_ends, hall e g]) _ hrg
      ext j
      have hj : j ∈ C.model.boundary Finset.univ (C.model.faceAtoms f) ↔ j ∈ ({e, g} : Finset E) := by
        rw [hboundary, he]
      simp only [Budget.Map.boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Budget.Map.boundary, Finset.mem_filter]
      tauto

theorem card_le_thirty (hall : ∀ e f, (G.arc e).ends = (G.arc f).ends)
    (hl : C.model.Legal) : Fintype.card E ≤ 30 := by
  by_cases hm : 2 ≤ Fintype.card E
  swap
  · omega
  have hc := connected C hall
  let len (f : Fin C.faceCount) :=
    (C.complement.walk ⟨f, ⟨0, by rw [C.complement.connected_graph_disks hc]; decide⟩⟩).card
  have degree (f : Fin C.faceCount) :
      3 ≤ len f + 3 * Budget.Map.k (C.model.faceAtoms f) := by
    by_cases hs : len f ≤ 2
    · obtain ⟨b, hb, hed⟩ := faceEdges_walk C hall f
      have heq : b = ⟨f, ⟨0, by rw [C.complement.connected_graph_disks hc]; decide⟩⟩ := by
        cases b with
        | mk g i =>
          dsimp at hb
          subst g
          congr 1
          apply Fin.ext
          have hi := i.isLt
          have hf := C.complement.connected_graph_disks hc f
          omega
      have hp := small_positive C hall hm hl f b hb hed (by simpa only [heq] using hs)
      omega
    · omega
  have hsum := Finset.sum_le_sum (fun f (_ : f ∈ Finset.univ) ↦ degree f)
  have hlen : ∑ f, len f = 2 * Fintype.card E := by
    have h := C.complement.sum_walk_card
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.sum_sigma] at h
    have hone (f : Fin C.faceCount) :
        (∑ i : Fin (C.complement.boundaryCount f), (C.complement.walk ⟨f, i⟩).card) = len f := by
      have hf := C.complement.connected_graph_disks hc f
      have hsub : Subsingleton (Fin (C.complement.boundaryCount f)) := by rw [hf]; infer_instance
      letI := hsub
      let i0 : Fin (C.complement.boundaryCount f) := ⟨0, by omega⟩
      have hu : (Finset.univ : Finset (Fin (C.complement.boundaryCount f))) = {i0} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim _ _
      rw [hu, Finset.sum_singleton]
    simp_rw [hone] at h
    omega
  have hk := C.model.total_face_budget
  have hu : C.model.unused.card ≤ 6 := by
    calc
      _ ≤ (Finset.univ : Finset Mark).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 6 := by decide
  have hv : C.tamedSystem.vertices.card ≤ 6 := by
    calc
      _ ≤ (Finset.univ : Finset Mark).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 6 := by decide
  have he := C.complement.euler
  simp_rw [C.complement.connected_graph_disks hc] at he
  simp only [Int.reduceSub, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at he
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hlen, hk, Fintype.card_fin] at hsum
  norm_num at he
  change (C.tamedSystem.vertices.card : ℤ) - Fintype.card E +
    C.faceCount = 2 at he
  omega

end Homogeneous

local instance (priority := 2000) boundEdgeDecidableEq (s : Finset Vertex) :
    DecidableEq (Budget.LocalEdge s) := fun a b ↦ Classical.propDecidable (a = b)

theorem homogeneous_face_bound (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4l : BasedLoopIsotopy) (fill : SameBaseLoopFillings)
    (s : Finset Vertex) (hs : IsFace s)
    (hall : ∀ v ∈ s, ∀ w ∈ s, v.ends = w.ends) : s.card ≤ 30 := by
  by_cases hn : s.Nonempty
  · letI : Nonempty (Budget.LocalEdge s) := ⟨⟨hn.choose, hn.choose_spec⟩⟩
    let D := faceData c1 c1r c3 c1e s hs
    have h := Homogeneous.card_le_thirty D.certificate (fun e f ↦ by
      rw [← D.certificate.model_ends, ← D.certificate.model_ends, D.ends, D.ends]
      exact hall e.1 e.2 f.1 f.2) (D.legal c2a c4i c4l fill)
    simpa only [Fintype.card_coe] using h
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty]
    omega

/-- Uniformly covers all faces of A, including arbitrary mixtures of loops
and parallel arcs. The bound is coarse: 64 possible endpoint sets times 30. -/
theorem face_card_le_1920 (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4l : BasedLoopIsotopy) (fill : SameBaseLoopFillings)
    (s : Finset Vertex) (hs : s ∈ A.faces) : s.card ≤ 1920 := by
  have hf (r : Finset Mark) : (s.filter (fun v ↦ v.ends = r)).card ≤ 30 := by
    apply homogeneous_face_bound c1 c1r c3 c1e c2a c4i c4l fill
      _ (A.downward (Finset.filter_subset _ _) hs)
    intro v hv w hw
    exact (Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm
  have he := Finset.card_eq_sum_card_fiberwise (s := s)
    (t := (Finset.univ : Finset (Finset Mark))) (f := Vertex.ends)
    (by intro v hv; exact Finset.mem_univ _)
  rw [he]
  calc
    _ ≤ ∑ _r : Finset Mark, 30 := Finset.sum_le_sum (fun r _ ↦ hf r)
    _ = 1920 := by simp [Fintype.card_finset]

theorem bad_card_le_1920 (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c4i : InteriorEndpointIsotopy)
    (c4l : BasedLoopIsotopy) (fill : SameBaseLoopFillings)
    (s : Finset Vertex) (hs : s ∈ A.faces) : (badFiltration.bv s).card ≤ 1920 :=
  (Finset.card_le_card (badFiltration.bv_subset s)).trans
    (face_card_le_1920 c1 c1r c3 c1e c2a c4i c4l fill s hs)

end Topo.ConditionalCurveContractibility
