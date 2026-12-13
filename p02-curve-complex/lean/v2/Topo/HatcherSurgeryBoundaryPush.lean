import Topo.HatcherSurgeryFiniteCut
import Topo.PLBigonSurgeryParallel

/-! A real proper push from a disk boundary into its interior, retaining
shared endpoint labels and an explicit proper homotopy. No crossing-control
or obstacle-relative collar existence statement is assumed here. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs JointMinimalPosition Topo.PLBigonSurgery

theorem hatDisk_simple (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (η : C(unitInterval, Circle))
    (hη : ∀ s t, η s = η t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) :
    ∀ s t, hatDisk ρ hρ0 hρ η s = hatDisk ρ hρ0 hρ η t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  intro s t h
  have hn : hatProf ρ s = hatProf ρ t := by
    rw [← hatDisk_norm ρ hρ0 hρ η s, ← hatDisk_norm ρ hρ0 hρ η t, h]
  have he : (hatProf ρ s : ℂ) * (η s : ℂ) = (hatProf ρ t : ℂ) * (η t : ℂ) :=
    congrArg Subtype.val h
  rw [hn] at he
  have hp : (hatProf ρ t : ℂ) ≠ 0 := by exact_mod_cast (hatProf_pos hρ0 hρ t).ne'
  exact hη s t (Subtype.ext (mul_left_cancel₀ hp he))

theorem hatDisk_at_zero (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (η : C(unitInterval, Circle)) :
    hatDisk ρ hρ0 hρ η 0 = GenusTwo.boundaryPoint (η 0) := by
  apply Subtype.ext
  simp [hatDisk, hatProf, GenusTwo.boundaryPoint]

theorem hatDisk_at_one (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (η : C(unitInterval, Circle)) :
    hatDisk ρ hρ0 hρ η 1 = GenusTwo.boundaryPoint (η 1) := by
  apply Subtype.ext
  simp [hatDisk, hatProf, GenusTwo.boundaryPoint]

theorem hatDisk_at_profile_zero (η : C(unitInterval, Circle)) (s : unitInterval) :
    hatDisk 0 (by norm_num) (by norm_num) η s = GenusTwo.boundaryPoint (η s) := by
  apply Subtype.ext
  simp [hatDisk, hatProf, GenusTwo.boundaryPoint]

theorem hatDisk_inside (ρ : ℝ) (hρ0 : 0 < ρ) (hρ : ρ < 1)
    (η : C(unitInterval, Circle)) (s : unitInterval) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    ‖(hatDisk ρ hρ0.le hρ η s).1‖ < 1 := by
  rw [hatDisk_norm]
  apply lt_of_le_of_ne (hatProf_le_one hρ0.le s)
  exact fun he ↦ ((hatProf_eq_one_iff hρ0 s).mp he).elim hs0 hs1

theorem scale_profile_bounds (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : unitInterval) :
    0 ≤ (t : ℝ) * ρ ∧ (t : ℝ) * ρ ≤ ρ ∧ (t : ℝ) * ρ < 1 := by
  have hle := mul_le_mul_of_nonneg_right t.2.2 hρ0
  simp only [one_mul] at hle
  exact ⟨mul_nonneg t.2.1 hρ0, hle, hle.trans_lt hρ1⟩

def boundaryPushDisk (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (η : C(unitInterval, Circle)) : C(unitInterval × unitInterval, GenusTwo.Disk) :=
  ⟨fun st ↦ hatDisk ((st.2 : ℝ) * ρ) (scale_profile_bounds ρ hρ0 hρ1 st.2).1
    (scale_profile_bounds ρ hρ0 hρ1 st.2).2.2 η st.1, by
    apply Continuous.subtype_mk
    change Continuous (fun st : unitInterval × unitInterval ↦
      (hatProf ((st.2 : ℝ) * ρ) st.1 : ℂ) * (η st.1 : ℂ))
    have hcη : Continuous (fun st : unitInterval × unitInterval ↦ (η st.1 : ℂ)) :=
      continuous_subtype_val.comp (η.continuous.comp continuous_fst)
    exact (Complex.continuous_ofReal.comp (by unfold hatProf; fun_prop)).mul hcη⟩

theorem proper_carrier_mark (a : ProperArc) {x : Space} (hx : x ∈ a.carrier)
    (hm : x ∈ marks) : x = mark a.first ∨ x = mark a.last := by
  obtain ⟨s, rfl⟩ := hx
  by_cases hs0 : s = 0
  · exact Or.inl (hs0 ▸ a.start)
  by_cases hs1 : s = 1
  · exact Or.inr (hs1 ▸ a.finish)
  exact False.elim (a.avoids s hs0 hs1 hm)

/-- A boundary proper arc, including a based circle, has a simple push into
the disk side in any neighborhood. The homotopy fixes the actual endpoint
marks and keeps every interior parameter away from all six marks. -/
theorem exists_boundary_push {D : Set Space} (P : DiskPatch D) (a : ProperArc)
    (hAD : a.carrier ⊆ frontier D) {O : Set Space} (hO : IsOpen O)
    (hAO : a.carrier ⊆ O) :
    ∃ b : ProperArc, Nonempty (ProperHomotopy a b) ∧
      (b.carrier \ marks) ⊆ interior D ∧ b.carrier ⊆ O := by
  let forbidden := marks \ {mark a.first, mark a.last}
  have hf : forbidden.Finite := marks_finite.sdiff
  let U := O ∩ forbiddenᶜ
  have hU : IsOpen U := hO.inter hf.isClosed.isOpen_compl
  have hAU : a.carrier ⊆ U := by
    intro x hx
    refine ⟨hAO hx, ?_⟩
    intro hm
    exact hm.2 (by
      rcases proper_carrier_mark a hx hm.1 with he | he
      · exact Or.inl he
      · exact Or.inr he)
  let q := DiskArc.Patch.patchCoordinates P
  let η : C(unitInterval, Circle) :=
    ⟨fun s ↦ (bdryHomeo P).symm ⟨a.param s, hAD (Set.mem_range_self s)⟩,
      (bdryHomeo P).symm.continuous.comp (a.param.continuous.subtype_mk
        (fun s ↦ hAD (Set.mem_range_self s)))⟩
  have hη : ∀ s, q.map (GenusTwo.boundaryPoint (η s)) = a.param s := by
    intro s
    exact congrArg Subtype.val ((bdryHomeo P).apply_symm_apply
      ⟨a.param s, hAD (Set.mem_range_self s)⟩)
  have hηsimple : ∀ s t, η s = η t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro s t he
    apply a.simple
    rw [← hη s, ← hη t, he]
  let Jset : Set GenusTwo.Disk := Set.range (fun s ↦ GenusTwo.boundaryPoint (η s))
  have hJc : IsCompact Jset := isCompact_range
    (GenusTwoPreimages.disk_boundaryPoint_continuous.comp η.continuous)
  have hJU : Jset ⊆ q.map ⁻¹' U := by
    rintro x ⟨s, rfl⟩
    change q.map (GenusTwo.boundaryPoint (η s)) ∈ U
    rw [hη s]
    exact hAU (Set.mem_range_self s)
  obtain ⟨ε, hε, hth⟩ := hJc.exists_thickening_subset_open (hU.preimage q.map.continuous) hJU
  let ρ : ℝ := min (1 / 2) (ε / 2)
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρ1 : ρ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hρε : ρ < ε := (min_le_right _ _).trans_lt (by linarith)
  let K := boundaryPushDisk ρ hρ0.le hρ1 η
  let F : C(unitInterval × unitInterval, Space) := q.map.comp K
  have hFU : ∀ s t, F (s, t) ∈ U := by
    intro s t
    apply hth
    rw [Metric.mem_thickening_iff]
    refine ⟨GenusTwo.boundaryPoint (η s), Set.mem_range_self s, ?_⟩
    exact (hatDisk_dist _ (scale_profile_bounds ρ hρ0.le hρ1 t).1
      (scale_profile_bounds ρ hρ0.le hρ1 t).2.2 η s).trans_lt
        ((scale_profile_bounds ρ hρ0.le hρ1 t).2.1.trans_lt hρε)
  have hF0 : ∀ s, F (s, 0) = a.param s := by
    intro s
    change q.map (hatDisk (((0 : unitInterval) : ℝ) * ρ)
      (scale_profile_bounds ρ hρ0.le hρ1 0).1
      (scale_profile_bounds ρ hρ0.le hρ1 0).2.2 η s) = _
    simpa only [Set.Icc.coe_zero, zero_mul, hatDisk_at_profile_zero] using hη s
  have hFs0 : ∀ t, F (0, t) = mark a.first := by
    intro t
    change q.map (hatDisk ((t : ℝ) * ρ)
      (scale_profile_bounds ρ hρ0.le hρ1 t).1
      (scale_profile_bounds ρ hρ0.le hρ1 t).2.2 η 0) = _
    rw [hatDisk_at_zero, hη, a.start]
  have hFs1 : ∀ t, F (1, t) = mark a.last := by
    intro t
    change q.map (hatDisk ((t : ℝ) * ρ)
      (scale_profile_bounds ρ hρ0.le hρ1 t).1
      (scale_profile_bounds ρ hρ0.le hρ1 t).2.2 η 1) = _
    rw [hatDisk_at_one, hη, a.finish]
  have hFint : ∀ s t, s ≠ 0 → s ≠ 1 → t ≠ 0 → F (s, t) ∈ interior D := by
    intro s t hs0 hs1 ht0
    apply (q.inside _).mpr
    have ht : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm
      (fun he ↦ ht0 (Subtype.ext he)))
    exact hatDisk_inside _ (mul_pos ht hρ0)
      (scale_profile_bounds ρ hρ0.le hρ1 t).2.2 η s hs0 hs1
  have hend0 : mark a.first ∈ frontier D := a.start ▸ hAD (Set.mem_range_self 0)
  have hend1 : mark a.last ∈ frontier D := a.finish ▸ hAD (Set.mem_range_self 1)
  have hFavoids : ∀ s t, s ≠ 0 → s ≠ 1 → F (s, t) ∉ marks := by
    intro s t hs0 hs1 hm
    by_cases ht0 : t = 0
    · rw [ht0, hF0] at hm
      exact a.avoids s hs0 hs1 hm
    have hmem : F (s, t) ∈ ({mark a.first, mark a.last} : Set Space) := by
      by_contra hn
      exact (hFU s t).2 ⟨hm, hn⟩
    rcases hmem with he | he
    · exact hend0.2 (he ▸ hFint s t hs0 hs1 ht0)
    · exact hend1.2 (he ▸ hFint s t hs0 hs1 ht0)
  let b : ProperArc := {
    first := a.first
    last := a.last
    param := ⟨fun s ↦ F (s, 1), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    start := hFs0 1
    finish := hFs1 1
    avoids s hs0 hs1 := hFavoids s 1 hs0 hs1
    simple s t he := by
      apply hatDisk_simple ρ hρ0.le hρ1 η hηsimple s t
      apply q.injective
      change q.map (hatDisk (((1 : unitInterval) : ℝ) * ρ)
        (scale_profile_bounds ρ hρ0.le hρ1 1).1
        (scale_profile_bounds ρ hρ0.le hρ1 1).2.2 η s) =
        q.map (hatDisk (((1 : unitInterval) : ℝ) * ρ)
          (scale_profile_bounds ρ hρ0.le hρ1 1).1
          (scale_profile_bounds ρ hρ0.le hρ1 1).2.2 η t) at he
      simpa only [Set.Icc.coe_one, one_mul] using he }
  refine ⟨b, ⟨{
    first_eq := rfl
    last_eq := rfl
    map := F
    source := hF0
    target := fun _ ↦ rfl
    start := hFs0
    finish := hFs1
    avoids := hFavoids }⟩, ?_, ?_⟩
  · rintro x ⟨⟨s, rfl⟩, hm⟩
    have hs0 : s ≠ 0 := by
      intro he
      exact hm (by rw [he, b.start]; exact Set.mem_range_self _)
    have hs1 : s ≠ 1 := by
      intro he
      exact hm (by rw [he, b.finish]; exact Set.mem_range_self _)
    exact hFint s 1 hs0 hs1 (by norm_num)
  · rintro x ⟨s, rfl⟩
    exact (hFU s 1).1

end Topo.MarkedSphere.HatcherSurgery
