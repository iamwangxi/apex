import Topo.ArcSurgeryConnectionGuard
import Mathlib.Analysis.Convex.PathConnected

/-! A relative disk normalization primitive: a proper arc to a second
boundary endpoint can be chosen to contain a prescribed proper-arc prefix.
This is proved from the frozen proper-arc extension, without crossings. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Connection
open ClassicalInputs Topo.PLBigonSurgery

def discLine (p q : ClosedDisc) : C(unitInterval, ClosedDisc) :=
  ⟨fun s ↦ discMix s p q, discMix_continuous.comp
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))⟩

theorem discLine_val (p q : ClosedDisc) (s : unitInterval) :
    (discLine p q s).1 = (1 - (s : ℝ)) • p.1 + (s : ℝ) • q.1 := rfl

@[simp] theorem discLine_zero (p q : ClosedDisc) : discLine p q 0 = p := discMix_zero p q
@[simp] theorem discLine_one (p q : ClosedDisc) : discLine p q 1 = q := discMix_one p q

theorem discLine_injective {p q : ClosedDisc} (hpq : p ≠ q) : Function.Injective (discLine p q) := by
  intro s t he
  have hv := congrArg Subtype.val he
  change (1 - (s : ℝ)) • p.1 + (s : ℝ) • q.1 =
    (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1 at hv
  have he' : AffineMap.lineMap p.1 q.1 (s : ℝ) = AffineMap.lineMap p.1 q.1 (t : ℝ) := by
    simpa only [AffineMap.lineMap_apply_module] using hv
  exact Subtype.ext (AffineMap.lineMap_injective ℝ (fun h ↦ hpq (Subtype.ext h)) he')

def properChord (p q : ClosedDisc) (hp : p ∈ discBoundary) (hq : q ∈ discBoundary)
    (hpq : p ≠ q) : ProperDiskArc where
  param := discLine p q
  injective := discLine_injective hpq
  boundary_exact s := by
    constructor
    · intro hs
      by_cases hs0 : s = 0
      · exact Or.inl hs0
      by_cases hs1 : s = 1
      · exact Or.inr hs1
      have hi := discMix_inside hs0 hs1 hpq
      exact False.elim (hi.ne hs)
    · rintro (rfl | rfl)
      · simpa only [discLine_zero] using hp
      · simpa only [discLine_one] using hq

theorem boundary_chords_meet_at_inner (p v q : ClosedDisc)
    (hp : p ∈ discBoundary) (hq : q ∈ discBoundary) (hv : v ∈ discInside)
    (hpq : p ≠ q) {s t : unitInterval}
    (he : discLine p v s = discLine v q t) : s = 1 ∧ t = 0 := by
  have he' := congrArg Subtype.val he
  change (1 - (s : ℝ)) • p.1 + (s : ℝ) • v.1 =
    (1 - (t : ℝ)) • v.1 + (t : ℝ) • q.1 at he'
  have hh := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - (s : ℝ) • v.1 - (t : ℝ) • q.1) he'
  have hr : ((1 - (t : ℝ)) • v.1 + (t : ℝ) • q.1) -
      (s : ℝ) • v.1 - (t : ℝ) • q.1 = ((1 - (t : ℝ)) - (s : ℝ)) • v.1 := by
    simp only [sub_smul, one_smul]
    abel
  rw [add_sub_cancel_right, hr] at hh
  have hc : (1 - (t : ℝ)) - (s : ℝ) = (1 - (s : ℝ)) - (t : ℝ) := by ring
  rw [hc] at hh
  have hnorm := abs_norm_sub_norm_le ((1 - (s : ℝ)) • p.1) ((t : ℝ) • q.1)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr s.2.2), abs_of_nonneg t.2.1, hp, hq,
    mul_one, mul_one, hh, norm_smul, Real.norm_eq_abs] at hnorm
  have hzero : |(1 - (s : ℝ)) - (t : ℝ)| = 0 := by
    have hn := abs_nonneg ((1 - (s : ℝ)) - (t : ℝ))
    change ‖v.1‖ < 1 at hv
    nlinarith
  have hst : 1 - (s : ℝ) = (t : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp hzero)
  rw [hst, sub_self, zero_smul, ← smul_sub] at hh
  have ht : (t : ℝ) = 0 := (smul_eq_zero.mp hh).resolve_right
    (fun h ↦ hpq (Subtype.ext (sub_eq_zero.mp h)))
  refine ⟨Subtype.ext ?_, Subtype.ext ht⟩
  change (s : ℝ) = 1
  linarith

theorem prefix_chord_in_left (p r : ClosedDisc) (u : unitInterval) (hu : u ≤ mid) :
    discLine p r u ∈ Set.range (discLine p (discLine p r mid)) := by
  let s : unitInterval := ⟨2 * (u : ℝ), by
    constructor
    · linarith [u.2.1]
    · change (u : ℝ) ≤ 1 / 2 at hu
      linarith⟩
  refine ⟨s, ?_⟩
  apply Subtype.ext
  rw [discLine_val, discLine_val, discLine_val]
  change (1 - 2 * (u : ℝ)) • p.1 + (2 * (u : ℝ)) •
    ((1 - (1 / 2 : ℝ)) • p.1 + (1 / 2 : ℝ) • r.1) = (1 - (u : ℝ)) • p.1 + (u : ℝ) • r.1
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  congr 1 <;> congr 1 <;> ring

theorem suffix_chord_in_right (p r : ClosedDisc) (u : unitInterval) (hu : mid ≤ u) :
    discLine p r u ∈ Set.range (discLine r (discLine p r mid)) := by
  let s : unitInterval := ⟨2 * (1 - (u : ℝ)), by
    constructor
    · linarith [u.2.2]
    · change 1 / 2 ≤ (u : ℝ) at hu
      linarith⟩
  refine ⟨s, ?_⟩
  apply Subtype.ext
  rw [discLine_val, discLine_val, discLine_val]
  change (1 - 2 * (1 - (u : ℝ))) • r.1 + (2 * (1 - (u : ℝ))) •
    ((1 - (1 / 2 : ℝ)) • p.1 + (1 / 2 : ℝ) • r.1) =
      (1 - (u : ℝ)) • p.1 + (u : ℝ) • r.1
  rw [smul_add, smul_smul, smul_smul, add_left_comm, ← add_smul]
  congr 1 <;> congr 1 <;> ring

theorem chord_extension_meets_only_at_join (p r q : ClosedDisc)
    (hp : p ∈ discBoundary) (hr : r ∈ discBoundary) (hq : q ∈ discBoundary)
    (hpr : p ≠ r) (hpq : p ≠ q) (hrq : r ≠ q) :
    Set.range (discLine p r) ∩ Set.range (discLine (discLine p r mid) q) =
      {discLine p r mid} := by
  let v := discLine p r mid
  have hv : v ∈ discInside := discMix_inside (by
    intro he; have hh := congrArg (fun s : unitInterval ↦ (s : ℝ)) he
    norm_num [mid] at hh) (by
    intro he; have hh := congrArg (fun s : unitInterval ↦ (s : ℝ)) he
    norm_num [mid] at hh) hpr
  apply Set.Subset.antisymm
  · rintro z ⟨⟨u, hu⟩, t, ht⟩
    by_cases hum : u ≤ mid
    · obtain ⟨s, hs⟩ := prefix_chord_in_left p r u hum
      have he := boundary_chords_meet_at_inner p v q hp hq hv hpq
        (hs.trans (hu.trans ht.symm))
      exact Set.mem_singleton_iff.mpr (ht.symm.trans (he.2 ▸ discLine_zero v q))
    · obtain ⟨s, hs⟩ := suffix_chord_in_right p r u (not_le.mp hum).le
      have he := boundary_chords_meet_at_inner r v q hr hq hv hrq
        (hs.trans (hu.trans ht.symm))
      exact Set.mem_singleton_iff.mpr (ht.symm.trans (he.2 ▸ discLine_zero v q))
  · rintro z rfl
    exact ⟨Set.mem_range_self mid, ⟨0, discLine_zero v q⟩⟩

theorem left_chord_range_is_prefix (p r : ClosedDisc) :
    Set.range (discLine p (discLine p r mid)) =
      discLine p r '' Set.Icc (0 : unitInterval) mid := by
  apply Set.Subset.antisymm
  · rintro z ⟨t, rfl⟩
    let u : unitInterval := ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
    refine ⟨u, ⟨u.2.1, ?_⟩, ?_⟩
    · change (t : ℝ) / 2 ≤ 1 / 2
      linarith [t.2.2]
    · apply Subtype.ext
      rw [discLine_val, discLine_val, discLine_val]
      change (1 - (t : ℝ) / 2) • p.1 + ((t : ℝ) / 2) • r.1 =
        (1 - (t : ℝ)) • p.1 + (t : ℝ) •
          ((1 - (1 / 2 : ℝ)) • p.1 + (1 / 2 : ℝ) • r.1)
      rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
      congr 1 <;> congr 1 <;> ring
  · rintro z ⟨u, hu, rfl⟩
    exact prefix_chord_in_left p r u hu.2

theorem exists_proper_prefix_extension_controlled (hS : ProperDiskArcSchoenflies) (f : ProperDiskArc)
    (q : ClosedDisc) (hq : q ∈ discBoundary) (hpq : f.param 0 ≠ q) :
    ∃ g : ProperDiskArc, g.param 0 = f.param 0 ∧ g.param 1 = q ∧
      f.param '' Set.Icc (0 : unitInterval) mid ⊆ Set.range g.param ∧
      (q ≠ f.param 1 → Set.range g.param ∩ Set.range f.param =
        f.param '' Set.Icc (0 : unitInterval) mid) := by
  let p := f.param 0
  let r := f.param 1
  have hp : p ∈ discBoundary := (f.boundary_exact 0).mpr (Or.inl rfl)
  have hr : r ∈ discBoundary := (f.boundary_exact 1).mpr (Or.inr rfl)
  have hpr : p ≠ r := fun he ↦ (by
    have hs := f.injective he
    have ht := congrArg (fun s : unitInterval ↦ (s : ℝ)) hs
    norm_num at ht)
  let c := properChord p r hp hr hpr
  obtain ⟨h, hfix, hmap⟩ := hS f c (discLine_zero p r).symm (discLine_one p r).symm
  let v := discLine p r mid
  have hv : v ∈ discInside := discMix_inside (by
    intro he; have hh := congrArg (fun s : unitInterval ↦ (s : ℝ)) he; norm_num [mid] at hh)
    (by intro he; have hh := congrArg (fun s : unitInterval ↦ (s : ℝ)) he; norm_num [mid] at hh) hpr
  have hpv : p ≠ v := fun he ↦ hv.ne (he ▸ hp)
  have hvq : v ≠ q := fun he ↦ hv.ne (he.symm ▸ hq)
  have hmeet : Set.range (discLine p v) ∩ Set.range (discLine v q) = {v} := by
    apply Set.Subset.antisymm
    · rintro z ⟨⟨s, hs⟩, t, ht⟩
      have he := boundary_chords_meet_at_inner p v q hp hq hv hpq (hs.trans ht.symm)
      exact Set.mem_singleton_iff.mpr (hs.symm.trans (he.1 ▸ discLine_one p v))
    · rintro z rfl
      exact ⟨⟨1, discLine_one p v⟩, ⟨0, discLine_zero v q⟩⟩
  obtain ⟨k, hki, hk0, hk1, hkr⟩ := concat_arc (discLine_injective hpv) (discLine_injective hvq)
    ((discLine_one p v).trans (discLine_zero v q).symm)
    (by simpa only [discLine_one] using hmeet)
  have hkboundary : ∀ s, k s ∈ discBoundary ↔ s = 0 ∨ s = 1 := by
    intro s
    constructor
    · intro hs
      have hm : k s ∈ Set.range (discLine p v) ∪ Set.range (discLine v q) := hkr ▸ Set.mem_range_self s
      rcases hm with ⟨u, hu⟩ | ⟨u, hu⟩
      · have hu0 : u = 0 := by
          by_contra hn
          by_cases hu1 : u = 1
          · have hb : v ∈ discBoundary := by
              simpa only [hu1, discLine_one] using
                (show discLine p v u ∈ discBoundary from hu.symm ▸ hs)
            exact hv.ne hb
          · exact (discMix_inside hn hu1 hpv).ne (hu.symm ▸ hs)
        have he : k s = k 0 := hu.symm.trans ((hu0 ▸ discLine_zero p v).trans (hk0.trans (discLine_zero p v)).symm)
        exact Or.inl (hki he)
      · have hu1 : u = 1 := by
          by_contra hn
          by_cases hu0 : u = 0
          · have hb : v ∈ discBoundary := by
              simpa only [hu0, discLine_zero] using
                (show discLine v q u ∈ discBoundary from hu.symm ▸ hs)
            exact hv.ne hb
          · exact (discMix_inside hu0 hn hvq).ne (hu.symm ▸ hs)
        have he : k s = k 1 := hu.symm.trans ((hu1 ▸ discLine_one v q).trans (hk1.trans (discLine_one v q)).symm)
        exact Or.inr (hki he)
    · rintro (rfl | rfl)
      · simpa only [hk0, discLine_zero] using hp
      · simpa only [hk1, discLine_one] using hq
  have hfixInv : ∀ z ∈ discBoundary, h.symm z = z := by
    intro z hz
    apply h.injective
    rw [Homeomorph.apply_symm_apply, hfix z hz]
  let g : ProperDiskArc := {
    param := ⟨h.symm ∘ k, h.symm.continuous.comp k.continuous⟩
    injective := h.symm.injective.comp hki
    boundary_exact s := by
      constructor
      · intro hs
        have he : k s = h.symm (k s) := (h.apply_symm_apply (k s)).symm.trans (hfix _ hs)
        exact (hkboundary s).mp (he.symm ▸ hs)
      · intro hs
        have hk := (hkboundary s).mpr hs
        change h.symm (k s) ∈ discBoundary
        rw [hfixInv _ hk]
        exact hk }
  have hprefix : f.param '' Set.Icc (0 : unitInterval) mid ⊆ Set.range g.param := by
    rintro z ⟨u, hu, rfl⟩
    have hc : c.param u ∈ Set.range k := by
      rw [hkr]
      exact Or.inl (prefix_chord_in_left p r u hu.2)
    obtain ⟨s, hs⟩ := hc
    refine ⟨s, ?_⟩
    change h.symm (k s) = f.param u
    rw [hs, ← hmap, Homeomorph.symm_apply_apply]
  refine ⟨g, ?_, ?_, hprefix, ?_⟩
  · change h.symm (k 0) = p
    rw [hk0, discLine_zero, hfixInv p hp]
  · change h.symm (k 1) = q
    rw [hk1, discLine_one, hfixInv q hq]
  · intro hqr
    apply Set.Subset.antisymm
    · rintro z ⟨⟨s, hs⟩, u, hu⟩
      have hku : k s = c.param u := by
        rw [← hmap]
        rw [hu, ← hs]
        exact (h.apply_symm_apply (k s)).symm
      have hks : k s ∈ Set.range (discLine p v) ∪ Set.range (discLine v q) :=
        hkr ▸ Set.mem_range_self s
      rcases hks with hleft | hright
      · rw [left_chord_range_is_prefix] at hleft
        obtain ⟨t, ht, htk⟩ := hleft
        refine ⟨t, ht, ?_⟩
        apply h.injective
        rw [hmap]
        exact htk.trans (hku.trans (by rw [← hmap, hu]))
      · have hkz : k s = v := Set.mem_singleton_iff.mp
          ((chord_extension_meets_only_at_join p r q hp hr hq hpr hpq hqr.symm).le
            ⟨⟨u, hku.symm⟩, hright⟩)
        refine ⟨mid, ⟨by norm_num [mid], le_rfl⟩, ?_⟩
        apply h.injective
        rw [hmap]
        exact hkz.symm.trans (hku.trans (by rw [← hmap, hu]))
    · rintro z ⟨u, hu, huz⟩
      exact ⟨hprefix ⟨u, hu, huz⟩, ⟨u, huz⟩⟩

theorem exists_proper_prefix_extension (hS : ProperDiskArcSchoenflies) (f : ProperDiskArc)
    (q : ClosedDisc) (hq : q ∈ discBoundary) (hpq : f.param 0 ≠ q) :
    ∃ g : ProperDiskArc, g.param 0 = f.param 0 ∧ g.param 1 = q ∧
      f.param '' Set.Icc (0 : unitInterval) mid ⊆ Set.range g.param := by
  obtain ⟨g, hg0, hg1, hp, _⟩ := exists_proper_prefix_extension_controlled hS f q hq hpq
  exact ⟨g, hg0, hg1, hp⟩

theorem align_to_proper_prefix_controlled (hS : ProperDiskArcSchoenflies) (f e : ProperDiskArc)
    (hstart : f.param 0 = e.param 0) :
    ∃ h : ClosedDisc ≃ₜ ClosedDisc, (∀ z ∈ discBoundary, h z = z) ∧
      f.param '' Set.Icc (0 : unitInterval) mid ⊆ h '' Set.range e.param ∧
      (e.param 1 ≠ f.param 1 → (h '' Set.range e.param) ∩ Set.range f.param =
        f.param '' Set.Icc (0 : unitInterval) mid) := by
  have hq : e.param 1 ∈ discBoundary := (e.boundary_exact 1).mpr (Or.inr rfl)
  have hpq : f.param 0 ≠ e.param 1 := by
    intro he
    have h01 := e.injective (hstart.symm.trans he)
    have hv := congrArg (fun s : unitInterval ↦ (s : ℝ)) h01
    norm_num at hv
  obtain ⟨g, hg0, hg1, hprefix, hmeet⟩ :=
    exists_proper_prefix_extension_controlled hS f (e.param 1) hq hpq
  obtain ⟨h, hfix, hmap⟩ := hS e g (hstart.symm.trans hg0.symm) hg1.symm
  have hr : Set.range g.param = h '' Set.range e.param := by
    apply Set.Subset.antisymm
    · rintro x ⟨s, hs⟩
      exact ⟨e.param s, Set.mem_range_self s, (hmap s).trans hs⟩
    · rintro x ⟨y, ⟨s, hs⟩, hyx⟩
      subst y
      exact ⟨s, (hmap s).symm.trans hyx⟩
  refine ⟨h, hfix, hprefix.trans hr.le, ?_⟩
  intro hne
  rw [← hr]
  exact hmeet hne

theorem align_to_proper_prefix (hS : ProperDiskArcSchoenflies) (f e : ProperDiskArc)
    (hstart : f.param 0 = e.param 0) :
    ∃ h : ClosedDisc ≃ₜ ClosedDisc, (∀ z ∈ discBoundary, h z = z) ∧
      f.param '' Set.Icc (0 : unitInterval) mid ⊆ h '' Set.range e.param := by
  obtain ⟨h, hfix, hp, _⟩ := align_to_proper_prefix_controlled hS f e hstart
  exact ⟨h, hfix, hp⟩

theorem ambient_align_to_proper_prefix (hS : ProperDiskArcSchoenflies) (hA : DiskAlexander)
    {D : Set Space} (P : DiskPatch D) (hDm : Disjoint D marks) (f e : ProperDiskArc)
    (hstart : f.param 0 = e.param 0) :
    let j := fun z : ClosedDisc ↦ (P.chart z).1
    ∃ H : AmbientIsotopy marks, (∀ t x, x ∉ D → H.slice t x = x) ∧
      j '' (f.param '' Set.Icc (0 : unitInterval) mid) ⊆
        H.slice 1 '' (j '' Set.range e.param) ∧
      (e.param 1 ≠ f.param 1 →
        (H.slice 1 '' (j '' Set.range e.param)) ∩ (j '' Set.range f.param) =
          j '' (f.param '' Set.Icc (0 : unitInterval) mid)) := by
  dsimp only
  let j := fun z : ClosedDisc ↦ (P.chart z).1
  obtain ⟨h, hfix, hprefix, hmeet⟩ := align_to_proper_prefix_controlled hS f e hstart
  obtain ⟨J, hJ⟩ := hA h hfix
  let K := diskConjugate P J
  let L : AmbientIsotopy {x : D | x.1 ∈ marks ∪ frontier D} := {
    slice := K.slice
    continuous := K.continuous
    at_zero := K.at_zero
    fixed := by
      intro t x hx
      rcases hx with hm | hb
      · exact False.elim (Set.disjoint_left.mp hDm x.2 hm)
      · exact K.fixed t x hb }
  let H := L.extendByIdentity P.closed
  have hj : Function.Injective j := Subtype.val_injective.comp P.chart.injective
  have he : ∀ z, H.slice 1 (j z) = j (h z) := by
    intro z
    rw [show H.slice 1 (j z) = (L.slice 1 (P.chart z)).1 from
      AmbientIsotopy.extendByIdentity_inside P.closed L 1 (P.chart z)]
    change (P.chart (J.slice 1 (P.chart.symm (P.chart z)))).1 = (P.chart (h z)).1
    rw [Homeomorph.symm_apply_apply, hJ]
  have himage : H.slice 1 '' (j '' Set.range e.param) = j '' (h '' Set.range e.param) := by
    rw [← Set.image_comp, ← Set.image_comp]
    congr 1
    funext z
    exact he z
  refine ⟨H, fun _ _ hx ↦ AmbientIsotopy.extensionValue_outside _ hx, ?_, ?_⟩
  · rw [himage]
    exact Set.image_mono hprefix
  · intro hne
    rw [himage, ← Set.image_inter hj, hmeet hne]

end Topo.MarkedSphere.HatcherSurgery.Connection
