import Topo.LoopMixedCircuit

/-! Actual face incidence selects the two darts of a mixed region. The
empty compact disk then gives based homotopy and corrected C4l isotopy. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon Topo.LoopPaths
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] (P : PlanarComplement N F)

theorem mem_loop_walk_of_side {d : E × Bool} {f : F}
    (hs : P.side d = f) (hcount : P.boundaryCount f = 1) (i : Fin (P.boundaryCount f)) :
    d ∈ P.walk ⟨f, i⟩ := by
  have hd := P.mem_dartBoundary d
  rcases h : P.dartBoundary d with ⟨g, j⟩
  have hg : g = f := by simpa only [side, h] using hs
  subst g
  have hj : j = i := by
    apply Fin.ext
    have := j.2
    have := i.2
    omega
  simpa only [h, hj] using hd

variable [Subsingleton G.Vertex] (v : G.Vertex)

include v in
theorem empty_pair_face_isotopic (c2a : JordanSchoenflies) (c4l : BasedLoopIsotopySplit)
    (hG : G.vertices = usedMarks G Finset.univ) (hV : G.vertices.card = 1)
    (hE : Fintype.card E = 2) (hc : IsConnected G.graph) (H : G.OpenEdgeLocalFlatness)
    (f : F) (e e' : E) (hneq : e ≠ e')
    (hfront : frontier (P.face f) = (G.arc e).1 ∪ (G.arc e').1)
    (hempty : Disjoint (P.face f) marks) (hess : MarkedSphere.Essential (G.arc e).1) :
    AmbientIsotopic marks (G.arc e).1 (G.arc e').1 := by
  have find_side (q : E) (hq : q = e ∨ q = e') : ∃ b, P.side (q, b) = f := by
    have hm := N.midpoint_mem_edge q
    have hf : N.band q (mid, mid) ∈ closure (P.face f) := by
      apply frontier_subset_closure
      rw [hfront]
      exact hq.elim (fun h ↦ Or.inl (h ▸ hm.1)) (fun h ↦ Or.inr (h ▸ hm.1))
    rcases P.edgeFaceIncidence_of_local_flatness H q f _ hm hf with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨be, hbe⟩ := find_side e (Or.inl rfl)
  obtain ⟨bf, hbf⟩ := find_side e' (Or.inr rfl)
  have hcount := P.connected_graph_disks hc f
  let i : Fin (P.boundaryCount f) := ⟨0, by omega⟩
  let b : Σ f, Fin (P.boundaryCount f) := ⟨f, i⟩
  have hde := P.mem_loop_walk_of_side hbe hcount i
  have hdf := P.mem_loop_walk_of_side hbf hcount i
  have hdd : (e, be) ≠ (e', bf) := fun he ↦ hneq (congrArg Prod.fst he)
  have hw := P.legal_mixed_walk_eq_pair hG hV hE hc b hdd hde hdf
  obtain ⟨D⟩ := P.one_boundary_piece_disk c2a hcount
  exact P.empty_mixed_walk_isotopic v c4l b hw hdd hempty D hess

end Topo.ClassicalInputs.PlanarComplement
