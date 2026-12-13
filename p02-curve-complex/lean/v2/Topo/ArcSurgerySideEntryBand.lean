import Topo.ArcSurgerySideOrdinaryWindow

/-! The radial boundary-band construction retains its actual parent-interior
field, so both endpoint normals enter the selected physical side. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.EntryBand
open ClassicalInputs JointMinimalPosition HatcherSurgery Topo.PLBigonSurgery Band

theorem exists_free_band {E R A O : Set Space} (P : DiskPatch E)
    {β : C(unitInterval, Space)} (hβ : Function.Injective β)
    (hβE : Set.range β ⊆ frontier E) (hβR : Set.range β ⊆ R)
    (hO : IsOpen O) (hβO : Set.range β ⊆ O)
    (hRaw : (R ∩ E) ∩ O ⊆ frontier E) (hOld : Disjoint A (interior E ∩ O)) :
    ∃ f : C(Rectangle, Space), Function.Injective f ∧
      (∀ t, f (t, 0) = β t) ∧ Set.range f ⊆ E ∩ O ∧
      R ∩ Set.range f ⊆ f '' RectSeam.bottom ∧ Disjoint A (f '' RectSeam.offBottom) ∧
      R ∩ Set.range f = Set.range β ∧ f '' RectSeam.offBottom ⊆ interior E := by
  let q := DiskArc.Patch.patchCoordinates P
  let H := bdryHomeo P
  let η : C(unitInterval, Circle) :=
    ⟨fun t ↦ H.symm ⟨β t, hβE (Set.mem_range_self t)⟩,
      H.symm.continuous.comp (β.continuous.subtype_mk _)⟩
  have hηβ : ∀ t, q.map (GenusTwo.boundaryPoint (η t)) = β t := by
    intro t
    exact congrArg Subtype.val (H.apply_symm_apply ⟨β t, hβE (Set.mem_range_self t)⟩)
  have hη : Function.Injective η := by
    intro s t he
    apply hβ
    rw [← hηβ s, ← hηβ t, he]
  let Jset : Set GenusTwo.Disk := Set.range (fun t ↦ GenusTwo.boundaryPoint (η t))
  have hJc : IsCompact Jset := isCompact_range
    (GenusTwoPreimages.disk_boundaryPoint_continuous.comp η.continuous)
  have hJO : Jset ⊆ q.map ⁻¹' O := by
    rintro z ⟨t, rfl⟩
    change q.map (GenusTwo.boundaryPoint (η t)) ∈ O
    rw [hηβ]
    exact hβO (Set.mem_range_self t)
  obtain ⟨ε, hε, hth⟩ := hJc.exists_thickening_subset_open (hO.preimage q.map.continuous) hJO
  let ρ : ℝ := min (1 / 2) (ε / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρ1 : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hρε : ρ < ε := (min_le_right _ _).trans_lt (by linarith)
  let f := q.map.comp (radialRectangle ρ hρ.le hρ1 η)
  have hfi : Function.Injective f := q.injective.comp (radialRectangle_injective hρ hρ1 hη)
  have hbase : ∀ t, f (t, 0) = β t := by
    intro t
    change q.map (radialRectangle ρ hρ.le hρ1 η (t, 0)) = _
    rw [radialRectangle_base, hηβ]
  have hFO : Set.range f ⊆ E ∩ O := by
    rintro y ⟨p, rfl⟩
    refine ⟨(q.equiv (radialRectangle ρ hρ.le hρ1 η p)).2, ?_⟩
    apply hth
    rw [Metric.mem_thickening_iff]
    exact ⟨GenusTwo.boundaryPoint (η p.1), Set.mem_range_self p.1,
      (radialRectangle_dist hρ.le hρ1 η p).trans_lt hρε⟩
  have hR : R ∩ Set.range f ⊆ f '' RectSeam.bottom := by
    rintro y ⟨hyR, hyF⟩
    have hyfront : y ∈ frontier E := hRaw ⟨⟨hyR, (hFO hyF).1⟩, (hFO hyF).2⟩
    obtain ⟨p, hp⟩ := hyF
    rw [← hp] at hyfront
    have hn : ‖(radialRectangle ρ hρ.le hρ1 η p).1‖ = 1 := (q.boundary _).mp hyfront
    rw [radialRectangle_norm, radius] at hn
    have hmul : ρ * (p.2 : ℝ) = 0 := by linarith
    have hd : p.2 = 0 := Subtype.ext ((mul_eq_zero.mp hmul).resolve_left hρ.ne')
    exact ⟨p, ⟨Set.mem_univ _, hd⟩, hp⟩
  have hA : Disjoint A (f '' RectSeam.offBottom) := by
    apply Set.disjoint_left.mpr
    rintro y hyA ⟨p, hp, hpy⟩
    have hi : f p ∈ interior E := (q.inside _).mpr (radialRectangle_inside hρ hρ1 η hp)
    have ho : f p ∈ O := (hFO (Set.mem_range_self p)).2
    exact Set.disjoint_left.mp hOld hyA (hpy ▸ ⟨hi, ho⟩)
  have hbottom : f '' RectSeam.bottom = Set.range β := by
    apply Set.Subset.antisymm
    · rintro y ⟨p, hp, hpy⟩
      have hd : p.2 = 0 := hp.2
      have he : f p = f (p.1, 0) := congrArg f (Prod.ext rfl hd)
      exact ⟨p.1, (hbase p.1).symm.trans (he.symm.trans hpy)⟩
    · rintro y ⟨t, ht⟩
      exact ⟨(t, 0), ⟨Set.mem_univ _, rfl⟩, (hbase t).trans ht⟩
  have hinside : f '' RectSeam.offBottom ⊆ interior E := by
    rintro y ⟨p, hp, rfl⟩
    exact (q.inside _).mpr (radialRectangle_inside hρ hρ1 η hp)
  refine ⟨f, hfi, hbase, hFO, hR, hA, ?_, hinside⟩
  apply Set.Subset.antisymm
  · intro y hy
    exact hbottom ▸ hR hy
  · intro y hy
    refine ⟨hβR hy, ?_⟩
    obtain ⟨t, ht⟩ := hy
    exact ⟨(t, 0), (hbase t).trans ht⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.EntryBand
