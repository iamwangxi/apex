import Topo.PLBigonSurgeryCrossingLocal

/-!
# Realizing an already constructed clean disk replacement

This proves the ambient-extension and crossing-control steps in the actual
sphere. `CleanDiskReplacement` is geometric data, not a classical input.
Existence of this data for an empty bigon is still a project obligation.
-/

noncomputable section
open Set Topology

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- The source and target arcs and disk are supplied explicitly. No isotopy,
intersection count, injection, or final transversality occurs in these fields. -/
structure CleanDiskReplacement {E : Type} (a b : Arc) (c : E → Arc)
    (U : Set Space) where
  disk : Set Space
  patch : DiskPatch disk
  in_neighborhood : disk ⊆ U
  no_marks : Disjoint disk marks
  source : ProperDiskArc
  target : ProperDiskArc
  source_exact : Subtype.val '' (patch.chart '' Set.range source.param) = a.1 ∩ disk
  same_start : source.param 0 = target.param 0
  same_finish : source.param 1 = target.param 1
  target_misses_b : Disjoint
    (Subtype.val '' (patch.chart '' Set.range target.param)) b.1
  target_misses_spectators : ∀ e, Disjoint
    (Subtype.val '' (patch.chart '' Set.range target.param)) (c e).1
  deleted : ∃ x, x ∈ a.interior ∩ b.interior ∧ x ∈ disk

theorem diskChart_boundary_iff {D : Set Space} (P : DiskPatch D) (x : D) :
    P.chart.symm x ∈ discBoundary ↔ x.1 ∈ frontier D := by
  rw [← P.boundary]
  constructor
  · intro hx
    exact ⟨x, ⟨P.chart.symm x, hx, P.chart.apply_symm_apply x⟩, rfl⟩
  · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
    have he : P.chart z = x := hzy.trans (Subtype.ext hyx)
    simpa only [← he, Homeomorph.symm_apply_apply] using hz

/-- Conjugation into a disk patch, fixing every boundary point. -/
def diskConjugate {D : Set Space} (P : DiskPatch D)
    (H : AmbientIsotopy discBoundary) :
    AmbientIsotopy {x : D | x.1 ∈ frontier D} where
  slice t := (P.chart.symm.trans (H.slice t)).trans P.chart
  continuous := P.chart.continuous.comp
    (H.continuous.comp ((P.chart.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  at_zero x := by simp [H.at_zero]
  fixed t x hx := by simp [H.fixed t (P.chart.symm x) ((diskChart_boundary_iff P x).mpr hx)]

/-- The proper-arc extension and Alexander inputs only realize the already
chosen replacement. The neighborhood is inherited from the supplied disk. -/
theorem realize_cleanDiskReplacement {E : Type} {a b : Arc} {c : E → Arc}
    {U : Set Space} (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (R : CleanDiskReplacement a b c U) :
    ∃ H : AmbientIsotopy marks,
      (∀ t x, x ∉ U → H.slice t x = x) ∧
      (a.map (isotopySlice H 1)).1 = (a.1 \ R.disk) ∪
        Subtype.val '' (R.patch.chart '' Set.range R.target.param) := by
  obtain ⟨h, hf, hi⟩ := hS R.source R.target R.same_start R.same_finish
  obtain ⟨J, hJ⟩ := hA h hf
  let K := diskConjugate R.patch J
  let L : AmbientIsotopy {x : R.disk | x.1 ∈ marks ∪ frontier R.disk} := {
    slice := K.slice
    continuous := K.continuous
    at_zero := K.at_zero
    fixed := by
      intro t x hx
      rcases hx with hm | hb
      · exact False.elim (Set.disjoint_left.mp R.no_marks x.2 hm)
      · exact K.fixed t x hb }
  let H := L.extendByIdentity R.patch.closed
  refine ⟨H, ?_, ?_⟩
  · intro t x hx
    exact AmbientIsotopy.extensionValue_outside _ (fun hd ↦ hx (R.in_neighborhood hd))
  · change H.slice 1 '' a.1 = _
    ext y
    constructor
    · rintro ⟨x, hxa, rfl⟩
      by_cases hxD : x ∈ R.disk
      · right
        have hxsource : x ∈ Subtype.val '' (R.patch.chart '' Set.range R.source.param) :=
          R.source_exact ▸ (show x ∈ a.1 ∩ R.disk from ⟨hxa, hxD⟩)
        obtain ⟨z, ⟨w, ⟨s, hs⟩, hw⟩, hzx⟩ := hxsource
        subst w
        have he : R.patch.chart (R.source.param s) = ⟨x, hxD⟩ :=
          hw.trans (Subtype.ext hzx)
        refine ⟨R.patch.chart (R.target.param s), ⟨R.target.param s,
          Set.mem_range_self s, rfl⟩, ?_⟩
        rw [show H.slice 1 x = (L.slice 1 ⟨x, hxD⟩).1 from
          AmbientIsotopy.extendByIdentity_inside R.patch.closed L 1 ⟨x, hxD⟩]
        change _ = (R.patch.chart (J.slice 1 (R.patch.chart.symm ⟨x, hxD⟩))).1
        rw [← he, Homeomorph.symm_apply_apply, hJ, hi]
      · left
        have he : H.slice 1 x = x := AmbientIsotopy.extensionValue_outside _ hxD
        simpa only [he] using (show x ∈ a.1 \ R.disk from ⟨hxa, hxD⟩)
    · rintro (⟨hya, hyD⟩ | hy)
      · exact ⟨y, hya, AmbientIsotopy.extensionValue_outside _ hyD⟩
      · obtain ⟨z, ⟨w, ⟨s, hs⟩, hw⟩, hzy⟩ := hy
        subst w
        have hsource : (R.patch.chart (R.source.param s)).1 ∈ a.1 ∩ R.disk := by
          rw [← R.source_exact]
          exact ⟨_, ⟨R.source.param s, Set.mem_range_self s, rfl⟩, rfl⟩
        refine ⟨(R.patch.chart (R.source.param s)).1, hsource.1, ?_⟩
        rw [show H.slice 1 (R.patch.chart (R.source.param s)).1 =
          (L.slice 1 (R.patch.chart (R.source.param s))).1 from
          AmbientIsotopy.extendByIdentity_inside R.patch.closed L 1
            (R.patch.chart (R.source.param s))]
        change (R.patch.chart (J.slice 1 (R.patch.chart.symm
          (R.patch.chart (R.source.param s))))).1 = y
        rw [Homeomorph.symm_apply_apply, hJ, hi]
        exact (congrArg Subtype.val hw).trans hzy

/-- A replacement lying inside D changes no point of the arc outside D. -/
theorem replacement_agrees_off_disk {a a' : Arc} {D T : Set Space}
    (heq : a'.1 = (a.1 \ D) ∪ T) (hT : T ⊆ D) :
    a'.1 ∩ Dᶜ = a.1 ∩ Dᶜ := by
  rw [heq]
  ext x
  constructor
  · rintro ⟨hx | hx, hn⟩
    · exact ⟨hx.1, hn⟩
    · exact False.elim (hn (hT hx))
  · rintro ⟨hx, hn⟩
    exact ⟨Or.inl ⟨hx, hn⟩, hn⟩

/-- The replacement introduces no intersections with a set it avoids. -/
theorem replacement_crossings {a a' b : Arc} {D T : Set Space}
    (heq : a'.1 = (a.1 \ D) ∪ T) (hT : Disjoint T b.1) :
    a'.interior ∩ b.interior = (a.interior ∩ b.interior) \ D := by
  ext x
  change ((x ∈ a'.1 ∧ x ∉ marks) ∧ x ∈ b.1 ∧ x ∉ marks) ↔
    ((x ∈ a.1 ∧ x ∉ marks) ∧ x ∈ b.1 ∧ x ∉ marks) ∧ x ∉ D
  rw [heq]
  constructor
  · rintro ⟨⟨ha | ht, hm⟩, hb⟩
    · exact ⟨⟨⟨ha.1, hm⟩, hb⟩, ha.2⟩
    · exact False.elim (Set.disjoint_left.mp hT ht hb.1)
  · rintro ⟨⟨⟨ha, hm⟩, hb⟩, hn⟩
    exact ⟨⟨Or.inl ⟨ha, hn⟩, hm⟩, hb⟩

theorem replacement_finiteCrossings {a a' b : Arc} {D T : Set Space}
    (hD : IsClosed D) (heq : a'.1 = (a.1 \ D) ∪ T) (hTD : T ⊆ D)
    (hTb : Disjoint T b.1) (hab : FiniteCrossings a b) :
    FiniteCrossings a' b := by
  have hcross := replacement_crossings heq hTb
  refine ⟨?_, ?_⟩
  · rw [hcross]
    exact hab.1.sdiff
  intro x hx
  have hxold : x ∈ (a.interior ∩ b.interior) \ D := hcross ▸ hx
  exact crossesAt_of_eqOn_open (hab.2 x hxold.1) hD.isOpen_compl hxold.2
    (replacement_agrees_off_disk heq hTD)

/-- The pairing is the actual identity on all surviving crossing points. -/
theorem replacement_crossingEmbeds {a a' b : Arc} {D T : Set Space}
    (heq : a'.1 = (a.1 \ D) ∪ T) (hTb : Disjoint T b.1) :
    CrossingEmbeds a' a b := by
  refine ⟨⟨fun x ↦ ⟨x.1, ?_⟩, ?_⟩⟩
  · have hx : x.1 ∈ (a.interior ∩ b.interior) \ D := by
      rw [← replacement_crossings heq hTb]
      exact x.2
    exact hx.1
  · intro x y h
    apply Subtype.ext
    exact congrArg (fun z : {x : Space // x ∈ a.interior ∩ b.interior} ↦ z.1) h

/-- All C5s conclusions follow from an explicitly supplied clean replacement.
This theorem deliberately does not assert that empty bigons supply one. -/
theorem surgery_of_cleanDiskReplacement {E : Type} {a b : Arc} {c : E → Arc}
    {U : Set Space} (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    (hab : FiniteCrossings a b) (hac : ∀ e, FiniteCrossings a (c e))
    (R : CleanDiskReplacement a b c U) :
    ∃ H : AmbientIsotopy marks,
      (∀ t x, x ∉ U → H.slice t x = x) ∧
      FiniteCrossings (a.map (isotopySlice H 1)) b ∧
      crossingCount (a.map (isotopySlice H 1)) b < crossingCount a b ∧
      ∀ e, FiniteCrossings (a.map (isotopySlice H 1)) (c e) ∧
        CrossingEmbeds (a.map (isotopySlice H 1)) a (c e) := by
  obtain ⟨H, hs, heq⟩ := realize_cleanDiskReplacement hS hA R
  have hTD : Subtype.val '' (R.patch.chart '' Set.range R.target.param) ⊆ R.disk := by
    rintro x ⟨y, _, rfl⟩
    exact y.2
  refine ⟨H, hs, replacement_finiteCrossings R.patch.closed heq hTD
    R.target_misses_b hab, ?_, ?_⟩
  · unfold crossingCount
    rw [replacement_crossings heq R.target_misses_b]
    apply Set.ncard_lt_ncard ⟨Set.sdiff_subset, ?_⟩ hab.1
    obtain ⟨x, hx, hxD⟩ := R.deleted
    intro hsub
    exact (hsub hx).2 hxD
  · intro e
    exact ⟨replacement_finiteCrossings R.patch.closed heq hTD
      (R.target_misses_spectators e) (hac e),
      replacement_crossingEmbeds heq (R.target_misses_spectators e)⟩

end Topo.PLBigonSurgery
