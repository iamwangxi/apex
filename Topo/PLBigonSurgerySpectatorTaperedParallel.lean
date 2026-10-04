import Topo.PLBigonSurgerySpectatorDistanceControl

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery.G2
open MarkedSphere ClassicalInputs

theorem parallel_arc_avoiding {D B : Set Space} (P : DiskPatch D)
    {β : C(unitInterval, Space)} (hβ : Function.Injective β)
    (hβD : Set.range β ⊆ frontier D) (hB : IsClosed B)
    (hβB : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → β t ∉ B) :
    ∃ γ : C(unitInterval, GenusTwo.Disk), Function.Injective γ ∧
      (∀ t, ‖(γ t).1‖ = 1 ↔ t = 0 ∨ t = 1) ∧
      (DiskArc.Patch.patchCoordinates P).map (γ 0) = β 0 ∧
      (DiskArc.Patch.patchCoordinates P).map (γ 1) = β 1 ∧
      ∀ t, t ≠ 0 → t ≠ 1 → (DiskArc.Patch.patchCoordinates P).map (γ t) ∉ B := by
  let q := DiskArc.Patch.patchCoordinates P
  let H := bdryHomeo P
  let η : C(unitInterval, Circle) :=
    ⟨fun t ↦ H.symm ⟨β t, hβD ⟨t, rfl⟩⟩, H.symm.continuous.comp (β.continuous.subtype_mk _)⟩
  have hcη : ∀ t, bdryCircle P (η t) = β t := by
    intro t
    have he := congrArg Subtype.val (H.apply_symm_apply ⟨β t, hβD ⟨t, rfl⟩⟩)
    rw [bdryHomeo_val] at he
    exact he
  have hηinj : Function.Injective η := fun s t he ↦ hβ (by rw [← hcη s, ← hcη t, he])
  have hqb : ∀ z : Circle, q.map (GenusTwo.boundaryPoint z) = bdryCircle P z := fun _ ↦ rfl
  let A : Set ℂ := Subtype.val '' (q.map ⁻¹' B) ∪ {0}
  have hAc : IsClosed A :=
    ((hB.preimage q.map.continuous).isCompact.image continuous_subtype_val).isClosed.union
      isClosed_singleton
  have hAne : A.Nonempty := ⟨0, Or.inr rfl⟩
  have hηA : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → ((η t : Circle) : ℂ) ∉ A := by
    intro t ht0 ht1
    rintro (⟨z, hzB, hze⟩ | hz0)
    · have hze' : z = GenusTwo.boundaryPoint (η t) := Subtype.ext hze
      rw [hze'] at hzB
      change q.map (GenusTwo.boundaryPoint (η t)) ∈ B at hzB
      rw [hqb, hcη] at hzB
      exact hβB t ht0 ht1 hzB
    · have hn := Circle.norm_coe (η t)
      rw [hz0, norm_zero] at hn
      norm_num at hn
  let k : unitInterval → ℝ := fun t ↦ min (1 / 4) (Metric.infDist ((η t : Circle) : ℂ) A / 2)
  let ρ : unitInterval → ℝ := fun t ↦ k t * (4 * (t : ℝ) * (1 - (t : ℝ)))
  have hkc : Continuous k := continuous_const.min
    (((Metric.continuous_infDist_pt A).comp
      (continuous_subtype_val.comp η.continuous)).div_const 2)
  have hρc : Continuous ρ := hkc.mul (by fun_prop)
  have hk0 : ∀ t, 0 ≤ k t := fun t ↦ le_min (by norm_num)
    (div_nonneg Metric.infDist_nonneg (by norm_num))
  have hρbounds : ∀ t, 0 ≤ ρ t ∧ ρ t ≤ 1 / 4 ∧
      ρ t ≤ Metric.infDist ((η t : Circle) : ℂ) A / 2 := by
    intro t
    have haux := hat_aux t
    have hkl : k t ≤ 1 / 4 := min_le_left _ _
    have hkr : k t ≤ Metric.infDist ((η t : Circle) : ℂ) A / 2 := min_le_right _ _
    change 0 ≤ k t * _ ∧ k t * _ ≤ 1 / 4 ∧ k t * _ ≤ _
    exact ⟨mul_nonneg (hk0 t) haux.1, by nlinarith [hk0 t], by nlinarith [hk0 t]⟩
  have hρpos : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → 0 < ρ t := by
    intro t ht0 ht1
    have hd : 0 < Metric.infDist ((η t : Circle) : ℂ) A :=
      (hAc.notMem_iff_infDist_pos hAne).mp (hηA t ht0 ht1)
    have hk : 0 < k t := lt_min (by norm_num) (by positivity)
    have ht0' : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 (fun he ↦ ht0 (Subtype.ext he.symm))
    have ht1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun he ↦ ht1 (Subtype.ext he))
    exact mul_pos hk (mul_pos (mul_pos (by norm_num) ht0') (sub_pos.mpr ht1'))
  have hρ0 : ρ 0 = 0 := by simp [ρ]
  have hρ1 : ρ 1 = 0 := by simp [ρ]
  let γ : C(unitInterval, GenusTwo.Disk) :=
    ⟨fun t ↦ dpt ((1 - ρ t) • ((η t : Circle) : ℂ)) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [(hρbounds t).2.1]),
        Circle.norm_coe, mul_one]
      linarith [(hρbounds t).1]),
      Continuous.subtype_mk
        ((continuous_const.sub hρc).smul (continuous_subtype_val.comp η.continuous)) _⟩
  have hγnorm : ∀ t, ‖(γ t).1‖ = 1 - ρ t := by
    intro t
    change ‖(1 - ρ t) • ((η t : Circle) : ℂ)‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [(hρbounds t).2.1]),
      Circle.norm_coe, mul_one]
  have hγinj : Function.Injective γ := by
    intro s t h
    have hn : 1 - ρ s = 1 - ρ t := by rw [← hγnorm s, ← hγnorm t, h]
    have he := congrArg Subtype.val h
    change (1 - ρ s) • ((η s : Circle) : ℂ) = (1 - ρ t) • ((η t : Circle) : ℂ) at he
    rw [hn] at he
    have hne : ((1 - ρ t : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (show 1 - ρ t ≠ 0 by linarith [(hρbounds t).2.1])
    rw [Complex.real_smul, Complex.real_smul] at he
    have hη : ((η s : Circle) : ℂ) = ((η t : Circle) : ℂ) := mul_left_cancel₀ hne he
    exact hηinj (Subtype.ext hη)
  refine ⟨γ, hγinj, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [hγnorm]
    constructor
    · intro he
      by_cases ht0 : t = 0
      · exact Or.inl ht0
      by_cases ht1 : t = 1
      · exact Or.inr ht1
      have hp := hρpos t ht0 ht1
      linarith
    · rintro (rfl | rfl) <;> simp only [hρ0, hρ1, sub_zero]
  · have he : γ 0 = GenusTwo.boundaryPoint (η 0) := by
      apply Subtype.ext
      change (1 - ρ 0) • ((η 0 : Circle) : ℂ) = _
      simp only [hρ0, sub_zero, one_smul]
      rfl
    rw [he, hqb, hcη]
  · have he : γ 1 = GenusTwo.boundaryPoint (η 1) := by
      apply Subtype.ext
      change (1 - ρ 1) • ((η 1 : Circle) : ℂ) = _
      simp only [hρ1, sub_zero, one_smul]
      rfl
    rw [he, hqb, hcη]
  · intro t ht0 ht1 htB
    have hmem : (γ t).1 ∈ A := Or.inl ⟨γ t, htB, rfl⟩
    exact boundary_smul_avoids (Circle.norm_coe (η t)) (hρpos t ht0 ht1)
      (by linarith [(hρbounds t).2.1]) (hρbounds t).2.2 hmem

theorem targetArc_avoiding {D B : Set Space} (P : DiskPatch D)
    {β : C(unitInterval, Space)} (hβ : Function.Injective β)
    (hβD : Set.range β ⊆ frontier D) (hB : IsClosed B)
    (hβB : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → β t ∉ B) :
    ∃ tgt : ProperDiskArc, (P.chart (tgt.param 0)).1 = β 0 ∧
      (P.chart (tgt.param 1)).1 = β 1 ∧
      ∀ t, t ≠ 0 → t ≠ 1 → (P.chart (tgt.param t)).1 ∉ B := by
  obtain ⟨γ, hγi, hγb, hγ0, hγ1, hγB⟩ := parallel_arc_avoiding P hβ hβD hB hβB
  let pm : C(unitInterval, ClosedDisc) :=
    ⟨fun t ↦ DiskArc.Patch.complexDiscEquiv (γ t),
      DiskArc.Patch.complexDiscEquiv.continuous.comp γ.continuous⟩
  have hinj : Function.Injective pm := fun s t h ↦
    hγi (DiskArc.Patch.complexDiscEquiv.injective h)
  have hbd : ∀ t, pm t ∈ discBoundary ↔ t = 0 ∨ t = 1 := by
    intro t
    change ‖(DiskArc.Patch.complexDiscEquiv (γ t)).1‖ = 1 ↔ _
    rw [complexDiscEquiv_norm]
    exact hγb t
  exact ⟨⟨pm, hinj, hbd⟩, hγ0, hγ1, hγB⟩

end Topo.PLBigonSurgery.G2
