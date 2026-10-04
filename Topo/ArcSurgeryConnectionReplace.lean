import Topo.ArcSurgeryConnectionChart
import Topo.PLBigonSurgeryDiskReplacement

/-! Realize an exhibited crossing window replacement using the two frozen
disk inputs. No window existence, rank, or arc-complex compatibility is an
input. Unlike the G1 interface, the target may have one retained beta crossing. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Connection
open ClassicalInputs Topo.PLBigonSurgery

structure PatchReplacement (a : Arc) where
  disk : Set Space
  patch : DiskPatch disk
  no_marks : Disjoint disk marks
  source : ProperDiskArc
  target : ProperDiskArc
  source_exact : Subtype.val '' (patch.chart '' Set.range source.param) = a.1 ∩ disk
  same_start : source.param 0 = target.param 0
  same_finish : source.param 1 = target.param 1

def PatchReplacement.targetCarrier {a : Arc} (R : PatchReplacement a) : Set Space :=
  Subtype.val '' (R.patch.chart '' Set.range R.target.param)

theorem PatchReplacement.target_subset {a : Arc} (R : PatchReplacement a) :
    R.targetCarrier ⊆ R.disk := by
  rintro x ⟨z, _, rfl⟩
  exact z.2

theorem realize_patchReplacement (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    {a : Arc} (R : PatchReplacement a) :
    ∃ H : AmbientIsotopy marks,
      (∀ t x, x ∉ R.disk → H.slice t x = x) ∧
      (a.map (isotopySlice H 1)).1 = (a.1 \ R.disk) ∪ R.targetCarrier := by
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
  refine ⟨H, fun _ _ hx ↦ AmbientIsotopy.extensionValue_outside _ hx, ?_⟩
  change H.slice 1 '' a.1 = _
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
    · exact Or.inl (by
        have he : H.slice 1 x = x := AmbientIsotopy.extensionValue_outside _ hxD
        simpa only [he] using (show x ∈ a.1 \ R.disk from ⟨hxa, hxD⟩))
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

theorem crossing_formula {a a' b : Arc} {D T : Set Space}
    (he : a'.1 = (a.1 \ D) ∪ T) :
    a'.interior ∩ b.interior = ((a.interior ∩ b.interior) \ D) ∪
      ((T \ marks) ∩ b.interior) := by
  ext x
  change (((x ∈ a'.1 ∧ x ∉ marks) ∧ x ∈ b.1 ∧ x ∉ marks)) ↔ _
  rw [he]
  constructor
  · rintro ⟨⟨⟨ha, hn⟩ | ht, hm⟩, hb⟩
    · exact Or.inl ⟨⟨⟨ha, hm⟩, hb⟩, hn⟩
    · exact Or.inr ⟨⟨ht, hm⟩, hb⟩
  · rintro (⟨⟨⟨ha, hm⟩, hb⟩, hn⟩ | ⟨⟨ht, hm⟩, hb⟩)
    · exact ⟨⟨Or.inl ⟨ha, hn⟩, hm⟩, hb⟩
    · exact ⟨⟨Or.inr ht, hm⟩, hb⟩

theorem agrees_on_interior {a a' : Arc} {D T : Set Space}
    (he : a'.1 = (a.1 \ D) ∪ T) : a'.1 ∩ interior D = T ∩ interior D := by
  ext x
  rw [he]
  constructor
  · rintro ⟨⟨_, hn⟩ | ht, hi⟩
    · exact False.elim (hn (interior_subset hi))
    · exact ⟨ht, hi⟩
  · rintro ⟨ht, hi⟩
    exact ⟨Or.inr ht, hi⟩

theorem replacement_finiteCrossings {a a' b : Arc} {D T : Set Space}
    (hD : IsClosed D) (he : a'.1 = (a.1 \ D) ∪ T) (hTD : T ⊆ D)
    (houtside : ((a.interior ∩ b.interior) \ D).Finite)
    (htarget : ((T \ marks) ∩ b.interior).Finite)
    (hcross : ∀ x ∈ (a.interior ∩ b.interior) \ D, CrossesAt a b x)
    (hcharts : ∀ x ∈ (T \ marks) ∩ b.interior,
      ∃ C : CarrierCrossingChart T b.1 x, Set.range C.map ⊆ interior D) :
    FiniteCrossings a' b := by
  have hformula := crossing_formula (b := b) he
  refine ⟨hformula.symm ▸ houtside.union htarget, ?_⟩
  intro x hx
  rw [hformula] at hx
  rcases hx with hx | hx
  · exact crossesAt_of_eqOn_open (hcross x hx) hD.isOpen_compl hx.2
      (replacement_agrees_off_disk he hTD)
  · obtain ⟨C, hC⟩ := hcharts x hx
    exact C.toCrossesAt hC (agrees_on_interior he)

def properDiskArc_of_curve {D : Set Space} (P : DiskPatch D)
    (g : C(unitInterval, Space)) (hgi : Function.Injective g)
    (hgD : Set.range g ⊆ D) (hg0 : g 0 ∈ frontier D) (hg1 : g 1 ∈ frontier D)
    (hgint : ∀ s, s ≠ 0 → s ≠ 1 → g s ∈ interior D) : ProperDiskArc where
  param := ⟨fun s ↦ P.chart.symm ⟨g s, hgD (Set.mem_range_self s)⟩,
    P.chart.symm.continuous.comp (g.continuous.subtype_mk
      (fun s ↦ hgD (Set.mem_range_self s)))⟩
  injective := by
    intro s t he
    have he' := congrArg (fun z : ClosedDisc ↦ (P.chart z).1) he
    change (P.chart (P.chart.symm ⟨g s, hgD (Set.mem_range_self s)⟩)).1 =
      (P.chart (P.chart.symm ⟨g t, hgD (Set.mem_range_self t)⟩)).1 at he'
    exact hgi (by simpa only [Homeomorph.apply_symm_apply] using he')
  boundary_exact s := by
    change P.chart.symm ⟨g s, hgD (Set.mem_range_self s)⟩ ∈ discBoundary ↔ _
    rw [diskChart_boundary_iff]
    constructor
    · intro hs
      by_cases hs0 : s = 0
      · exact Or.inl hs0
      by_cases hs1 : s = 1
      · exact Or.inr hs1
      exact False.elim (hs.2 (hgint s hs0 hs1))
    · rintro (rfl | rfl)
      · exact hg0
      · exact hg1

theorem properDiskArc_of_curve_exact {D : Set Space} (P : DiskPatch D)
    (g : C(unitInterval, Space)) (hgi : Function.Injective g)
    (hgD : Set.range g ⊆ D) (hg0 : g 0 ∈ frontier D) (hg1 : g 1 ∈ frontier D)
    (hgint : ∀ s, s ≠ 0 → s ≠ 1 → g s ∈ interior D) :
    Subtype.val '' (P.chart '' Set.range (properDiskArc_of_curve P g hgi hgD hg0 hg1 hgint).param) =
      Set.range g := by
  ext x
  constructor
  · rintro ⟨z, ⟨u, ⟨s, hs⟩, huz⟩, hzx⟩
    subst u
    have he : (P.chart (P.chart.symm ⟨g s, hgD (Set.mem_range_self s)⟩)).1 = x :=
      (congrArg Subtype.val huz).trans hzx
    exact ⟨s, by simpa only [Homeomorph.apply_symm_apply] using he⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨_, ⟨s, rfl⟩, rfl⟩,
      congrArg Subtype.val (P.chart.apply_symm_apply ⟨g s, hgD (Set.mem_range_self s)⟩)⟩

end Topo.MarkedSphere.HatcherSurgery.Connection
