import Topo.RibbonLegalGeometry

/-! The regular-neighborhood complementary piece with one boundary is a
genuine closed disk, and its boundary has an explicit based nullhomotopy.
This is not the pinched closure of the original two-loop region. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs
open MarkedSphere RealRibbon

theorem JordanSides.closed_of_frontier {Z D : Set Space} (J : JordanSides Z)
    (hD : IsClosed D) (hc : IsConnected (interior D)) (hf : frontier D = Z) :
    ∃ b, D = closure (J.side b) := by
  have hiZ : interior D ⊆ Zᶜ := by
    intro x hx hZ
    rw [← hf] at hZ
    exact hZ.2 hx
  obtain ⟨x, hx⟩ := hc.nonempty
  have hxJ : x ∈ J.side false ∪ J.side true := J.cover.symm ▸ hiZ hx
  obtain ⟨b, hxb⟩ : ∃ b, x ∈ J.side b := by
    rcases hxJ with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  have hsideZ : J.side b ⊆ Zᶜ := by
    cases b
    · exact J.cover ▸ Set.subset_union_left
    · exact J.cover ▸ Set.subset_union_right
  have hsub : interior D ⊆ J.side b := by
    have h := hc.isPreconnected.subset_connectedComponentIn hx hiZ
    rwa [J.component b hxb] at h
  have hcover : J.side b ⊆ interior D ∪ Dᶜ := by
    intro y hy
    by_cases hyi : y ∈ interior D
    · exact Or.inl hyi
    · right
      intro hyD
      have hyf : y ∈ frontier D := by
        rw [hD.frontier_eq]
        exact ⟨hyD, hyi⟩
      exact hsideZ hy (hf ▸ hyf)
  have hd : Disjoint (interior D) Dᶜ :=
    Set.disjoint_left.mpr (fun _ hi hn ↦ hn (interior_subset hi))
  have hrev : J.side b ⊆ interior D := by
    rcases (J.connected_side b).isPreconnected.subset_or_subset isOpen_interior
      hD.isOpen_compl hd hcover with h | h
    · exact h
    · exact False.elim (h hxb (interior_subset hx))
  have hi : interior D = J.side b := Set.Subset.antisymm hsub hrev
  refine ⟨b, ?_⟩
  calc
    D = interior D ∪ frontier D := by
      rw [← closure_eq_interior_union_frontier, hD.closure_eq]
    _ = J.side b ∪ Z := by rw [hi, hf]
    _ = closure (J.side b) := by rw [closure_eq_self_union_frontier, J.boundary]

/-- Convex interpolation in an actual disk chart contracts a boundary circle
while preserving its chosen (possibly unmarked) base point. -/
theorem disk_circle_nullhomotopy {D : Set Space} (P : DiskPatch D)
    (f : C(Circle, Space)) (hf : Set.range f ⊆ D) :
    ∃ H : C(Circle × unitInterval, Space),
      (∀ z, H (z, 0) = f z) ∧ (∀ z, H (z, 1) = f 1) ∧
      (∀ t, H (1, t) = f 1) ∧ ∀ z t, H (z, t) ∈ D := by
  let A : Circle → ClosedDisc := fun z ↦ P.chart.symm ⟨f z, hf (Set.mem_range_self z)⟩
  have hA : Continuous A := P.chart.symm.continuous.comp
    (f.continuous.subtype_mk fun z ↦ hf (Set.mem_range_self z))
  let H : C(Circle × unitInterval, Space) :=
    ⟨fun p ↦ (P.chart (discMix p.2 (A p.1) (A 1))).1,
      continuous_subtype_val.comp (P.chart.continuous.comp
        (discMix_continuous.comp (continuous_snd.prodMk
          ((hA.comp continuous_fst).prodMk continuous_const))))⟩
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro z
    simp [H, A]
  · intro z
    simp [H, A]
  · intro t
    simp [H, A]
  · intro z t
    exact (P.chart (discMix t (A z) (A 1))).2

namespace PlanarComplement
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] (P : PlanarComplement N F)

theorem legal_piece_subset_face (f : F) : P.piece f ⊆ P.face f := by
  let : Nonempty F := ⟨f⟩
  intro x hx
  apply P.piece_mem_face hx
  intro hxG
  have hxN : x ∈ (interior N.carrier)ᶜ := by
    rw [← P.pieces_cover]
    exact Set.mem_iUnion.mpr ⟨f, hx⟩
  exact hxN (N.graph_inside hxG)

theorem legal_boundary_mem_carrier (f : F) (i : Fin (P.boundaryCount f)) (z : Circle) :
    P.boundaryParam f i z ∈ N.carrier := by
  apply N.closed.closure_eq ▸ frontier_subset_closure (s := N.carrier) ?_
  rw [P.neighborhood_boundary]
  apply Set.mem_iUnion.mpr
  refine ⟨f, ?_⟩
  rw [P.piece_boundary]
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_range_self z⟩

def legal_boundaryCore (f : F) (i : Fin (P.boundaryCount f)) : C(Circle, Space) :=
  ⟨fun z ↦ (N.retract ⟨P.boundaryParam f i z, P.legal_boundary_mem_carrier f i z⟩).1,
    continuous_subtype_val.comp (N.retract.continuous.comp
      ((P.boundaryParam f i).continuous.subtype_mk (P.legal_boundary_mem_carrier f i)))⟩

/-- C3's compact piece with one boundary, as opposed to the original graph
face closure, is recognized by C2a as a closed Jordan disk. -/
theorem one_boundary_piece_disk (c2a : JordanSchoenflies) {f : F}
    (hcount : P.boundaryCount f = 1) : Nonempty (DiskPatch (P.piece f)) := by
  let i : Fin (P.boundaryCount f) := ⟨0, by omega⟩
  have hi : ∀ j : Fin (P.boundaryCount f), j = i := by
    intro j
    apply Fin.ext
    have := j.2
    dsimp [i]
    omega
  have hfront : frontier (P.piece f) = Set.range (P.boundaryParam f i) := by
    rw [P.piece_boundary]
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      simpa only [hi j] using hj
    · intro hx
      exact ⟨i, hx⟩
  obtain ⟨J⟩ := c2a (P.boundaryParam f i) (P.boundary_embedding f i).injective
  obtain ⟨b, hb⟩ := J.closed_of_frontier (P.piece_closed f) (P.piece_interior f) hfront
  rw [hb]
  exact ⟨J.legal_diskPatch b⟩

theorem one_boundary_circle_fills (c2a : JordanSchoenflies) {f : F}
    (hcount : P.boundaryCount f = 1) (i : Fin (P.boundaryCount f)) :
    ∃ H : C(Circle × unitInterval, Space),
      (∀ z, H (z, 0) = P.boundaryParam f i z) ∧
      (∀ z, H (z, 1) = P.boundaryParam f i 1) ∧
      (∀ t, H (1, t) = P.boundaryParam f i 1) ∧
      ∀ z t, H (z, t) ∈ P.piece f := by
  obtain ⟨D⟩ := P.one_boundary_piece_disk c2a hcount
  apply disk_circle_nullhomotopy D
  intro x hx
  apply (P.piece_closed f).frontier_subset
  rw [P.piece_boundary]
  exact Set.mem_iUnion.mpr ⟨i, hx⟩

/-- The compact filling avoids every mark when the actual open face is
empty of marks. No marking assertion is extracted from just an open chart. -/
theorem one_boundary_circle_fills_avoiding_marks (c2a : JordanSchoenflies) {f : F}
    (hcount : P.boundaryCount f = 1) (i : Fin (P.boundaryCount f))
    (hempty : Disjoint (P.face f) marks) :
    ∃ H : C(Circle × unitInterval, Space),
      (∀ z, H (z, 0) = P.boundaryParam f i z) ∧
      (∀ z, H (z, 1) = P.boundaryParam f i 1) ∧
      (∀ t, H (1, t) = P.boundaryParam f i 1) ∧ ∀ z t, H (z, t) ∉ marks := by
  obtain ⟨H, hs, ht, hb, hD⟩ := P.one_boundary_circle_fills c2a hcount i
  refine ⟨H, hs, ht, hb, ?_⟩
  intro z t hm
  exact Set.disjoint_left.mp hempty (P.legal_piece_subset_face f (hD z t)) hm

/-- After the supplied neighborhood deformation, the boundary circuit in
the graph has an exhibited filling in carrier ∪ piece. This does not yet
normalize that circuit as a difference of two original based loops. -/
theorem legal_boundaryCore_fills (c2a : JordanSchoenflies) {f : F}
    (hcount : P.boundaryCount f = 1) (i : Fin (P.boundaryCount f)) :
    ∃ H : C(Circle × unitInterval, Space),
      (∀ z, H (z, 0) = P.legal_boundaryCore f i z) ∧
      (∀ z, H (z, 1) = P.boundaryParam f i 1) ∧
      ∀ z t, H (z, t) ∈ N.carrier ∪ P.piece f := by
  obtain ⟨A, hsource, htarget, _hfixed, hA⟩ := P.one_boundary_circle_fills c2a hcount i
  let B := P.boundaryParam f i
  let K : ContinuousMap.Homotopy (P.legal_boundaryCore f i) B := {
    toFun := fun p ↦ (N.deformation
      (⟨B p.2, P.legal_boundary_mem_carrier f i p.2⟩, unitInterval.symm p.1)).1
    continuous_toFun := continuous_subtype_val.comp (N.deformation.continuous.comp
      (((B.continuous.comp continuous_snd).subtype_mk
        (fun p ↦ P.legal_boundary_mem_carrier f i p.2)).prodMk
        (unitInterval.continuous_symm.comp continuous_fst)))
    map_zero_left := by
      intro z
      simp only [unitInterval.symm_zero, N.deformation_one, legal_boundaryCore,
        ContinuousMap.coe_mk, B]
    map_one_left := by
      intro z
      simp only [unitInterval.symm_one, N.deformation_zero] }
  let L : ContinuousMap.Homotopy B (ContinuousMap.const Circle (B 1)) := {
    toFun := fun p ↦ A (p.2, p.1)
    continuous_toFun := A.continuous.comp continuous_swap
    map_zero_left := hsource
    map_one_left := htarget }
  let H : C(Circle × unitInterval, Space) :=
    ⟨fun p ↦ (K.trans L) (p.2, p.1), (K.trans L).continuous.comp continuous_swap⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · intro z
    exact (K.trans L).map_zero_left z
  · intro z
    exact (K.trans L).map_one_left z
  · intro z t
    change (K.trans L) (t, z) ∈ N.carrier ∪ P.piece f
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · left
      exact (N.deformation _).2
    · right
      exact hA z _

/-- The deformation can meet the retained vertices. Every other mark is
excluded by the exact neighborhood marking and the empty face hypothesis. -/
theorem legal_boundaryCore_fills_avoiding_other_marks (c2a : JordanSchoenflies) {f : F}
    (hcount : P.boundaryCount f = 1) (i : Fin (P.boundaryCount f))
    (hempty : Disjoint (P.face f) marks) :
    ∃ H : C(Circle × unitInterval, Space),
      (∀ z, H (z, 0) = P.legal_boundaryCore f i z) ∧
      (∀ z, H (z, 1) = P.boundaryParam f i 1) ∧
      ∀ z t, H (z, t) ∉ marks \ G.vertexSet := by
  obtain ⟨H, hs, ht, hrange⟩ := P.legal_boundaryCore_fills c2a hcount i
  refine ⟨H, hs, ht, ?_⟩
  intro z t hm
  rcases hrange z t with hN | hD
  · exact hm.2 (N.marks_exact ▸ (show H (z, t) ∈ N.carrier ∩ marks from ⟨hN, hm.1⟩))
  · exact Set.disjoint_left.mp hempty (P.legal_piece_subset_face f hD) hm.1

end PlanarComplement
end Topo.ClassicalInputs

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E]

theorem legal_same_ends_pair_connected (G : ArcSystem E) (e f : E)
    (hends : (G.arc e).ends = (G.arc f).ends) : IsConnected (retainedGraph G {e, f}) := by
  have hpos : 0 < (G.arc e).ends.card := by
    rcases (G.arc e).ends_card with h | h <;> omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hve : mark v ∈ (G.arc e).1 := (mem_endpoints _ _).mp hv
  have hv' : v ∈ (G.arc f).ends := hends ▸ hv
  have hvf : mark v ∈ (G.arc f).1 := (mem_endpoints _ _).mp hv'
  rw [retainedGraph_pair]
  exact IsConnected.union ⟨mark v, hve, hvf⟩ (arc_connected _) (arc_connected _)

/-- Applying C1/C1r/C3 to the actual pair needs no new disk-existence input:
shared endpoints make its graph connected, so all C3 pieces have one boundary. -/
theorem legal_pair_certificate_disks
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies)
    (G : ArcSystem E) (e f : E) (hends : (G.arc e).ends = (G.arc f).ends) :
    ∃ D : Certificate (restrict G {e, f}),
      ∀ j, Nonempty (DiskPatch (D.complement.piece j)) := by
  obtain ⟨D⟩ := certificate_exists c1 c1r c3 (restrict G {e, f})
  have hret : retainedGraph (restrict G {e, f}) Finset.univ = retainedGraph G {e, f} := by
    ext x
    simp [retainedGraph, restrict, usedMarks]
  have hconn : IsConnected D.tamedSystem.graph := by
    rw [D.tamed_graph, hret]
    exact (legal_same_ends_pair_connected G e f hends).image _
      (D.motion.slice 1).continuous.continuousOn
  exact ⟨D, fun j ↦ D.complement.one_boundary_piece_disk c2a
    (D.complement.connected_graph_disks hconn j)⟩

end Topo.RealRibbon

namespace Topo.RealRibbon.Certificate
open MarkedSphere ClassicalInputs
variable {E : Type} [Fintype E] {G : ArcSystem E} (C : Certificate G)

/-- The empty original fixed-model pair region selects an actual empty face
of a separate certificate of the retained pair. Its compact piece is a disk.
This selection changes no original arc class; its one motion fixes all marks. -/
theorem legal_empty_pair_piece
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c2a : JordanSchoenflies)
    (H : C.tamedSystem.OpenEdgeLocalFlatness) {e f : E}
    (hends : (G.arc e).ends = (G.arc f).ends)
    {r : Finset (Budget.Atom E (Fin C.faceCount))}
    (hr : C.model.IsRegion {e, f} r) (hk : Budget.Map.k r = 0) :
    ∃ D : Certificate (restrict G {e, f}),
      (∀ d, OctahedralPL (D.tamedSystem.arc d).1) ∧ ∃ j,
        D.face j = C.realize r ∧ D.complement.boundaryCount j = 1 ∧
        Nonempty (DiskPatch (D.complement.piece j)) ∧
        Disjoint (D.complement.face j) marks := by
  obtain ⟨D, hPL⟩ := certificate_with_PL_exists c1 c1r c3 (restrict G {e, f})
  have hret : retainedGraph (restrict G {e, f}) Finset.univ = retainedGraph G {e, f} := by
    ext x
    simp [retainedGraph, restrict, usedMarks]
  let R : Components (retainedGraph (restrict G {e, f}) Finset.univ)ᶜ :=
    componentsCongr (congrArg Set.compl hret.symm)
      (C.dictionaryOfLocalFlatness H {e, f} ⟨r, hr⟩)
  obtain ⟨j, hj⟩ := D.componentEquiv.surjective R
  have hface : D.face j = C.realize r := by
    have heq := congrArg Subtype.val hj
    change D.face j = R.1 at heq
    have hR : R.1 = C.realize r :=
      (componentsCongr_set (congrArg Set.compl hret.symm)
        (C.dictionaryOfLocalFlatness H {e, f} ⟨r, hr⟩)).trans
        (C.dictionaryOfLocalFlatness_realize H {e, f} ⟨r, hr⟩)
    exact heq.trans hR
  have hconn : IsConnected D.tamedSystem.graph := by
    rw [D.tamed_graph, hret]
    exact (legal_same_ends_pair_connected G e f hends).image _
      (D.motion.slice 1).continuous.continuousOn
  have hcount := D.complement.connected_graph_disks hconn j
  refine ⟨D, hPL, j, hface, hcount, D.complement.one_boundary_piece_disk c2a hcount, ?_⟩
  apply Set.disjoint_left.mpr
  rintro x hx ⟨v, rfl⟩
  have hx' : mark v ∈ D.face j := by
    change D.motion.slice 1 (mark v) ∈ D.complement.face j
    rw [D.motion.fixed 1 _ ⟨v, rfl⟩]
    exact hx
  rw [hface] at hx'
  exact Set.disjoint_left.mp (C.realize_no_marks hk) hx' (Set.mem_range_self v)

end Topo.RealRibbon.Certificate
