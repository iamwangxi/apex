import Topo.LoopBandHomotopy

/-! Fill the two-dart compact boundary circuit and rewrite it as two based
band-side loops in the actual punctured sphere. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon Topo.LoopPaths
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] (P : PlanarComplement N F)

def loopNext (d : E × Bool) : E × Bool := P.rotation (ClassicalInputs.flip d)

theorem loop_pair_next {b : Σ f, Fin (P.boundaryCount f)} {d d' : E × Bool}
    (hw : P.walk b = {d, d'}) (hne : d ≠ d') :
    P.loopNext d = d' ∧ P.loopNext d' = d := by
  let q := Budget.Map.flip.trans P.rotation
  have hd : d ∈ P.walk b := by simp [hw]
  have hd' : d' ∈ P.walk b := by simp [hw]
  have hmem (c : E × Bool) (hc : c ∈ P.walk b) : q c ∈ P.walk b := by
    rw [P.walk_eq_orbit hc]
    simpa only [Budget.Map.orbit, pow_one, q] using pow_mem_orbit q c 1
  have hnext : q d = d' := by
    have hh := hmem d hd
    rw [hw] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with hfix | hnext
    · have hp : ∀ n : ℕ, (q ^ n) d = d := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => simpa only [pow_succ, Equiv.Perm.mul_apply, hfix] using ih
      rw [P.walk_eq_orbit hd] at hd'
      obtain ⟨n, _hn, he⟩ := Finset.mem_image.mp hd'
      exact False.elim (hne ((hp n).symm.trans he))
    · exact hnext
  have hnext' : q d' = d := by
    have hh := hmem d' hd'
    rw [hw] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with hh | hh
    · exact hh
    · exact False.elim (hne (q.injective (hnext.trans hh.symm)))
  exact ⟨hnext, hnext'⟩

variable [Subsingleton G.Vertex] (v : G.Vertex)

def loopHeight (d : E × Bool) : unitInterval :=
  if d.2 then (if P.sideChoice d.1 then 0 else 1) else (if P.sideChoice d.1 then 1 else 0)

def loopSide (d : E × Bool) := N.slicePath v d.1 d.2 (P.loopHeight d)

theorem loopSide_val (d : E × Bool) (t : unitInterval) :
    (P.loopSide v d t).1 = sideCurve N P.sideChoice d t := by
  cases d with
  | mk e b => cases b <;> rfl

theorem loopSector_disk (d : E × Bool) (t : unitInterval) :
    P.sector d t ∈ Set.range (N.vertexDisk v) := by
  have h := frontier_subset_closure (P.sector_vertex d (Set.mem_range_self t))
  rw [(N.vertex_embedding _).isClosed_range.closure_eq] at h
  simpa only [Subsingleton.elim (origin N (ClassicalInputs.flip d)) v] using h

def loopSectorMap (d : E × Bool) : C(unitInterval, FilledSphere v.1) :=
  ⟨fun t ↦ ⟨P.sector d t, N.carrier_avoids_other_marks v (by
      rw [N.union]
      exact Or.inl (Set.mem_iUnion.mpr ⟨v, P.loopSector_disk v d t⟩))⟩,
    (P.sector d).continuous.subtype_mk _⟩

def loopSectorTo (d d' : E × Bool) (hh : P.loopNext d = d') :
    Path (P.loopSide v d 1) (P.loopSide v d' 0) where
  toFun := P.loopSectorMap v d
  continuous_toFun := (P.loopSectorMap v d).continuous
  source' := by
    apply Subtype.ext
    change P.sector d 0 = _
    rw [P.sector_start]
    exact (P.loopSide_val v d 1).symm
  target' := by
    apply Subtype.ext
    change P.sector d 1 = _
    have hh' : P.rotation (ClassicalInputs.flip d) = d' := hh
    rw [P.sector_finish, hh']
    exact (P.loopSide_val v d' 0).symm

theorem walk_curve_piece (b : Σ f, Fin (P.boundaryCount f)) {d : E × Bool}
    (hd : d ∈ P.walk b) {x : Space}
    (hx : x ∈ Set.range (sideCurve N P.sideChoice d) ∪ Set.range (P.sector d)) :
    x ∈ P.piece b.1 := by
  apply (P.piece_closed b.1).frontier_subset
  rw [P.piece_boundary]
  apply Set.mem_iUnion.mpr
  refine ⟨b.2, ?_⟩
  rw [P.walk_range b ⟨d, hd⟩]
  exact Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd, hx⟩⟩

def loopPieceMap (f : F) (he : Disjoint (P.face f) marks) :
    C(P.piece f, FilledSphere v.1) :=
  ⟨fun x ↦ ⟨x.1, fun hm ↦ Set.disjoint_left.mp he (P.legal_piece_subset_face f x.2) hm.1⟩,
    continuous_subtype_val.subtype_mk _⟩

def loopPieceDisk (f : F) (he : Disjoint (P.face f) marks) (D : DiskPatch (P.piece f)) :
    C(ClosedDisc, FilledSphere v.1) :=
  (P.loopPieceMap v f he).comp ⟨D.chart, D.chart.continuous⟩

theorem loopPieceDisk_embedding (f : F) (he : Disjoint (P.face f) marks)
    (D : DiskPatch (P.piece f)) : IsEmbedding (P.loopPieceDisk v f he D) := by
  have hraw : IsEmbedding (fun z : ClosedDisc ↦ (D.chart z).1) :=
    (Topology.IsEmbedding.subtypeVal : IsEmbedding ((↑) : P.piece f → Space)).comp D.chart.isEmbedding
  exact Topology.IsEmbedding.of_comp (P.loopPieceDisk v f he D).continuous
    (continuous_subtype_val : Continuous (fun x : FilledSphere v.1 ↦ x.1)) hraw

theorem loopPieceDisk_mem (f : F) (he : Disjoint (P.face f) marks)
    (D : DiskPatch (P.piece f)) {x : FilledSphere v.1} (hx : x.1 ∈ P.piece f) :
    x ∈ Set.range (P.loopPieceDisk v f he D) := by
  refine ⟨D.chart.symm ⟨x.1, hx⟩, ?_⟩
  apply Subtype.ext
  change (D.chart (D.chart.symm _)).1 = _
  rw [Homeomorph.apply_symm_apply]

set_option maxHeartbeats 2000000 in
-- Four dependent paths share the exact filled-sphere endpoints.
theorem empty_mixed_slice_relation
    (b : Σ f, Fin (P.boundaryCount f)) {d d' : E × Bool}
    (hw : P.walk b = {d, d'}) (hne : d ≠ d')
    (he : Disjoint (P.face b.1) marks) (D : DiskPatch (P.piece b.1)) :
    ((N.sliceLoop v d.1 d.2 (P.loopHeight d)).trans
      (N.sliceLoop v d'.1 d'.2 (P.loopHeight d'))).Homotopic (Path.refl (filledBase v.1)) := by
  obtain ⟨hn, hn'⟩ := P.loop_pair_next hw hne
  have hd : d ∈ P.walk b := by simp [hw]
  have hd' : d' ∈ P.walk b := by simp [hw]
  let A := P.loopSide v d
  let B := P.loopSide v d'
  let S := P.loopSectorTo v d d' hn
  let T := P.loopSectorTo v d' d hn'
  let R₀ := N.connector v _ (N.slice_endpoint v d.1 d.2 (P.loopHeight d) 0 (Or.inl rfl))
  let R₁ := N.connector v _ (N.slice_endpoint v d.1 d.2 (P.loopHeight d) 1 (Or.inr rfl))
  let R₂ := N.connector v _ (N.slice_endpoint v d'.1 d'.2 (P.loopHeight d') 0 (Or.inl rfl))
  let R₃ := N.connector v _ (N.slice_endpoint v d'.1 d'.2 (P.loopHeight d') 1 (Or.inr rfl))
  have hr₀ : ∀ t, R₀ t ∈ Set.range (N.filledDisk v) :=
    N.connector_range v (N.filledBand v d.1 (orient d.2 0, P.loopHeight d))
      (N.slice_endpoint v d.1 d.2 (P.loopHeight d) 0 (Or.inl rfl))
  have hr₁ : ∀ t, R₁ t ∈ Set.range (N.filledDisk v) :=
    N.connector_range v (N.filledBand v d.1 (orient d.2 1, P.loopHeight d))
      (N.slice_endpoint v d.1 d.2 (P.loopHeight d) 1 (Or.inr rfl))
  have hr₂ : ∀ t, R₂ t ∈ Set.range (N.filledDisk v) :=
    N.connector_range v (N.filledBand v d'.1 (orient d'.2 0, P.loopHeight d'))
      (N.slice_endpoint v d'.1 d'.2 (P.loopHeight d') 0 (Or.inl rfl))
  have hr₃ : ∀ t, R₃ t ∈ Set.range (N.filledDisk v) :=
    N.connector_range v (N.filledBand v d'.1 (orient d'.2 1, P.loopHeight d'))
      (N.slice_endpoint v d'.1 d'.2 (P.loopHeight d') 1 (Or.inr rfl))
  have hs : S.Homotopic (R₁.symm.trans R₂) := by
    apply paths_in_disk (N.filledDisk v) (N.filledDisk_embedding v)
    · intro t
      exact N.mem_filledDisk v (P.loopSector_disk v d t)
    · exact trans_mem R₁.symm R₂ (fun t ↦ hr₁ (unitInterval.symm t)) hr₂
  have ht : T.Homotopic (R₃.symm.trans R₀) := by
    apply paths_in_disk (N.filledDisk v) (N.filledDisk_embedding v)
    · intro t
      exact N.mem_filledDisk v (P.loopSector_disk v d' t)
    · exact trans_mem R₃.symm R₀ (fun t ↦ hr₃ (unitInterval.symm t)) hr₀
  have hA : ∀ t, A t ∈ Set.range (P.loopPieceDisk v b.1 he D) := by
    intro t
    apply P.loopPieceDisk_mem v b.1 he D
    rw [P.loopSide_val]
    exact P.walk_curve_piece b hd (Or.inl (Set.mem_range_self t))
  have hB : ∀ t, B t ∈ Set.range (P.loopPieceDisk v b.1 he D) := by
    intro t
    apply P.loopPieceDisk_mem v b.1 he D
    rw [P.loopSide_val]
    exact P.walk_curve_piece b hd' (Or.inl (Set.mem_range_self t))
  have hS : ∀ t, S t ∈ Set.range (P.loopPieceDisk v b.1 he D) := by
    intro t
    apply P.loopPieceDisk_mem v b.1 he D
    exact P.walk_curve_piece b hd (Or.inr (Set.mem_range_self t))
  have hT : ∀ t, T t ∈ Set.range (P.loopPieceDisk v b.1 he D) := by
    intro t
    apply P.loopPieceDisk_mem v b.1 he D
    exact P.walk_curve_piece b hd' (Or.inr (Set.mem_range_self t))
  have hcir : (A.trans (S.trans (B.trans T))).Homotopic (Path.refl (A 0)) := by
    apply paths_in_disk (P.loopPieceDisk v b.1 he D) (P.loopPieceDisk_embedding v b.1 he D)
    · exact trans_mem A _ hA (trans_mem S _ hS (trans_mem B T hB hT))
    · intro _t
      exact hA 0
  exact circuit_to_based A B S T R₀ R₁ R₂ R₃ hs ht hcir

end Topo.ClassicalInputs.PlanarComplement

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon Topo.LoopPaths
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] (P : PlanarComplement N F)
  [Subsingleton G.Vertex] (v : G.Vertex)

include v in
theorem empty_mixed_walk_isotopic (c4l : BasedLoopIsotopySplit)
    (b : Σ f, Fin (P.boundaryCount f)) {d d' : E × Bool}
    (hw : P.walk b = {d, d'}) (hne : d ≠ d')
    (he : Disjoint (P.face b.1) marks) (D : DiskPatch (P.piece b.1))
    (hess : MarkedSphere.Essential (G.arc d.1).1) :
    AmbientIsotopic marks (G.arc d.1).1 (G.arc d'.1).1 := by
  have hl (e : E) : (G.arc e).Loop := by
    change (G.arc e).ends.card = 1
    rw [N.ends e, Subsingleton.elim (N.tail e) v, Subsingleton.elim (N.head e) v]
    simp
  obtain ⟨a₀⟩ := (G.arc d.1).loop_iff_circle.mp (hl _)
  obtain ⟨b₀⟩ := (G.arc d'.1).loop_iff_circle.mp (hl _)
  obtain ⟨a, ha⟩ := N.normalize_loop_to_direction v d.1 a₀ d.2
  obtain ⟨c, hc⟩ := N.normalize_loop_to_direction v d'.1 b₀ d'.2
  have ha' := ha.trans (N.sliceLoop_homotopic_center v d.1 d.2 (P.loopHeight d)).symm
  have hc' := hc.trans (N.sliceLoop_homotopic_center v d'.1 d'.2 (P.loopHeight d')).symm
  have hcir := P.empty_mixed_slice_relation v b hw hne he D
  have hcancel := loop_cancel (N.sliceLoop v d.1 d.2 (P.loopHeight d))
    (N.sliceLoop v d'.1 d'.2 (P.loopHeight d')) hcir
  have hp : (cutCircle a v.1 (N.circle_base v d.1 a)).Homotopic
      (cutCircle c.reverse v.1 (N.circle_base v d'.1 c.reverse)) := by
    have hr : cutCircle c.reverse v.1 (N.circle_base v d'.1 c.reverse) =
        (cutCircle c v.1 (N.circle_base v d'.1 c)).symm :=
      cutCircle_reverse c v.1 (N.circle_base v d'.1 c)
    rw [hr]
    exact ha'.trans (hcancel.trans hc'.symm₂.symm)
  have H := based_homotopy_of_paths a c.reverse v.1
    (N.circle_base v d.1 a) (N.circle_base v d'.1 c.reverse) hp
  exact c4l.isotopic_of_essential a c.reverse
    ((N.circle_base v d.1 a).trans (N.circle_base v d'.1 c.reverse).symm) hess H

end Topo.ClassicalInputs.PlanarComplement
