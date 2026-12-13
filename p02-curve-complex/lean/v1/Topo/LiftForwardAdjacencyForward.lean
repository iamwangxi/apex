import Topo.LiftForwardAdjacencySharedEndpoint
import Topo.GenusTwoSphereComplex

/-! Proposition 6.1, forward adjacency.  The geometric theorem is quantified
 over actual essential curves whose carriers are the full inverse images;
 constructing those curve objects is the separate non-loop dictionary task. -/
noncomputable section
open Set Topology
namespace Topo.LiftForwardAdjacency
open MarkedSphere ClassicalInputs GenusTwoCoverInputs

/-- Global singleton intersection, with a genuine crossing, after C1 and
BranchRadialNormalization.  Both final sphere representatives remain in their original classes. -/
theorem forward_shared_representatives (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (a b : Arc) (hna : ¬ a.Loop) (hnb : ¬ b.Loop)
    (hd : Disjoint a.interior b.interior) {k : Mark}
    (hi : a.1 ∩ b.1 = {mark k}) :
    ∃ H K : AmbientIsotopy marks, ∃ w : GenusTwo.Space,
      C.p w = mark k ∧
      (C.p ⁻¹' (H.slice 1 '' a.1) ∩ C.p ⁻¹' (K.slice 1 '' b.1)) = {w} ∧
      SurfaceCurves.Transverse (C.p ⁻¹' (H.slice 1 '' a.1))
        (C.p ⁻¹' (K.slice 1 '' b.1)) := by
  obtain ⟨T, hpa, hpb, _, _, _⟩ := BranchRadialNormalizationPLRoute.tame_disjoint_pair hT a b hd
  let a₁ := a.map (isotopySlice T 1)
  let b₁ := b.map (isotopySlice T 1)
  have hna₁ : ¬ a₁.Loop := fun h ↦ hna ((a.map_loop _).mp h)
  have hnb₁ : ¬ b₁.Loop := fun h ↦ hnb ((b.map_loop _).mp h)
  have hi₁ : a₁.1 ∩ b₁.1 = {mark k} := by
    change T.slice 1 '' a.1 ∩ T.slice 1 '' b.1 = _
    rw [← Set.image_inter (T.slice 1).injective, hi, Set.image_singleton,
      T.fixed 1 _ ⟨k, rfl⟩]
  obtain ⟨D⟩ := hcompat k
  obtain ⟨N, M, hkeep, hcross⟩ := normalize_PL_shared C D a₁ b₁ hna₁ hnb₁ hpa hpb hi₁
  have hfull : C.p ⁻¹' (N.slice 1 '' a₁.1) ∩ C.p ⁻¹' (M.slice 1 '' b₁.1) = {D.point} := by
    rw [← Set.preimage_inter, hkeep 1, hi₁, ← D.projects_to,
      C.branch_preimage_singleton ⟨k, D.projects_to.symm⟩]
  have ht : SurfaceCurves.Transverse (C.p ⁻¹' (N.slice 1 '' a₁.1))
      (C.p ⁻¹' (M.slice 1 '' b₁.1)) := by
    refine ⟨hfull ▸ Set.finite_singleton _, ?_⟩
    intro x hx
    rw [hfull] at hx
    have hxw : x = D.point := hx
    exact hxw ▸ hcross
  have hHa : (T.trans N).slice 1 '' a.1 = N.slice 1 '' a₁.1 := by
    change (fun x ↦ N.slice 1 (T.slice 1 x)) '' a.1 = _
    rw [← Set.image_image]
    rfl
  have hHb : (T.trans M).slice 1 '' b.1 = M.slice 1 '' b₁.1 := by
    change (fun x ↦ M.slice 1 (T.slice 1 x)) '' b.1 = _
    rw [← Set.image_image]
    rfl
  refine ⟨T.trans N, T.trans M, D.point, D.projects_to, ?_, ?_⟩
  · rw [hHa, hHb]; exact hfull
  · rw [hHa, hHb]; exact ht

/-- The at-most-one transverse spectrum representative required for the
forward implication.  No lifting or curve-existence input is needed here. -/
theorem forward_transverse_representatives (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (a b : Arc) (hna : ¬ a.Loop) (hnb : ¬ b.Loop)
    (hd : Disjoint a.interior b.interior) (he : a.ends ≠ b.ends) :
    ∃ H K : AmbientIsotopy marks,
      SurfaceCurves.Transverse (C.p ⁻¹' (H.slice 1 '' a.1))
        (C.p ⁻¹' (K.slice 1 '' b.1)) ∧
      (C.p ⁻¹' (H.slice 1 '' a.1) ∩ C.p ⁻¹' (K.slice 1 '' b.1)).ncard ≤ 1 := by
  rcases intersection_cases a b hna hnb hd he with hi | ⟨k, hi⟩
  · have hfull : C.p ⁻¹' a.1 ∩ C.p ⁻¹' b.1 = ∅ := by
      rw [← Set.preimage_inter, hi, Set.preimage_empty]
    refine ⟨AmbientIsotopy.refl marks, AmbientIsotopy.refl marks, ?_, ?_⟩
    · change SurfaceCurves.Transverse (C.p ⁻¹' (id '' a.1)) (C.p ⁻¹' (id '' b.1))
      rw [Set.image_id, Set.image_id]
      exact ⟨hfull ▸ Set.finite_empty, by simp [hfull]⟩
    · change (C.p ⁻¹' (id '' a.1) ∩ C.p ⁻¹' (id '' b.1)).ncard ≤ 1
      simp only [Set.image_id, hfull, Set.ncard_empty, zero_le]
  · obtain ⟨H, K, w, _, hfull, ht⟩ := forward_shared_representatives C hcompat hT a b hna hnb hd hi
    exact ⟨H, K, ht, by rw [hfull, Set.ncard_singleton]⟩

/-- No shared endpoints: the ORIGINAL full preimages are disjoint. -/
theorem forward_no_shared_disjoint (C : Cover) (a b : Arc)
    (hd : Disjoint a.interior b.interior) (he : Disjoint a.ends b.ends) :
    Disjoint (C.p ⁻¹' a.1) (C.p ⁻¹' b.1) := by
  apply preimages_disjoint C
  rw [intersection_eq_common_endpoints a b hd,
    Finset.disjoint_iff_inter_eq_empty.mp he]
  simp

/-- No shared endpoints: geometric intersection is exactly zero, for any
actual curve objects representing the complete preimages. -/
theorem forward_no_shared_intersection (C : Cover) (a b : Arc)
    (hd : Disjoint a.interior b.interior) (he : Disjoint a.ends b.ends)
    (c d : GenusTwo.Curve) (hc : c.1 = C.p ⁻¹' a.1) (hdc : d.1 = C.p ⁻¹' b.1) :
    GenusTwo.geometricIntersection (SurfaceCurves.classOf c) (SurfaceCurves.classOf d) = 0 := by
  apply (SurfaceCurves.intersection_zero_iff _ _).mpr
  exact ⟨c, d, rfl, rfl, hc.symm ▸ hdc.symm ▸ forward_no_shared_disjoint C a b hd he⟩

/-- Forward adjacency for Proposition 6.1.  C1 supplies PL representatives,
H_cone supplies only fixed-projection coordinates, and HL preserves the
upstairs classes.  The infimum definition needs no minimum-position theorem. -/
theorem forward_geometric_intersection_le_one (C : Cover) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hl : UnbranchedHomotopyLifting)
    (a b : Arc) (hna : ¬ a.Loop) (hnb : ¬ b.Loop)
    (hd : Disjoint a.interior b.interior) (he : a.ends ≠ b.ends)
    (c d : GenusTwo.Curve) (hc : c.1 = C.p ⁻¹' a.1) (hdc : d.1 = C.p ⁻¹' b.1) :
    GenusTwo.geometricIntersection (SurfaceCurves.classOf c) (SurfaceCurves.classOf d) ≤ 1 := by
  obtain ⟨H, K, ht, hcount⟩ := forward_transverse_representatives C hcompat hT a b hna hnb hd he
  let c' := c.mapHomeomorph ((C.liftIsotopy hl H).slice 1)
  let d' := d.mapHomeomorph ((C.liftIsotopy hl K).slice 1)
  have hc' : c'.1 = C.p ⁻¹' (H.slice 1 '' a.1) := by
    change (C.liftIsotopy hl H).slice 1 '' c.1 = _
    rw [hc, C.liftIsotopy_image_preimage hl H]
  have hd' : d'.1 = C.p ⁻¹' (K.slice 1 '' b.1) := by
    change (C.liftIsotopy hl K).slice 1 '' d.1 = _
    rw [hdc, C.liftIsotopy_image_preimage hl K]
  have hcc : SurfaceCurves.classOf c' = SurfaceCurves.classOf c := by
    apply (SurfaceCurves.classOf_eq_iff _ _).mpr
    rw [hc', hc]
    exact (C.isotopic_preimages hl ⟨H, rfl⟩).symm
  have hdd : SurfaceCurves.classOf d' = SurfaceCurves.classOf d := by
    apply (SurfaceCurves.classOf_eq_iff _ _).mpr
    rw [hd', hdc]
    exact (C.isotopic_preimages hl ⟨K, rfl⟩).symm
  have ht' : SurfaceCurves.Transverse c'.1 d'.1 := by rw [hc', hd']; exact ht
  have hcount' : (c'.1 ∩ d'.1).ncard ≤ 1 := by rw [hc', hd']; exact hcount
  have hu := SurfaceCurves.intersection_le_count c' d' ht'
  rw [hcc, hdd] at hu
  exact hu.trans (by exact_mod_cast hcount')

end Topo.LiftForwardAdjacency
