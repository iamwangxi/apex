import Topo.PLBigonSurgeryComplementary

/-!
# Proper arcs parallel to a boundary arc of a disk patch

For an embedded interval `β` in the frontier of a disk patch `D` and any open set `O ⊇ range β`
there is a proper arc of the disk chart whose end points correspond to `β 0`, `β 1` and whose image
lies in `O`.  The arc is the single explicit formula `t ↦ (1 - ρ·4t(1-t))·η t` in the complex disk
chart, where `η` is the angular description of `β`; only uniform continuity of the chart is used.
-/

noncomputable section
open Set Topology Real

namespace Topo.PLBigonSurgery
open MarkedSphere ClassicalInputs

/-- Radial profile of the parallel arc. -/
def hatProf (ρ : ℝ) (t : unitInterval) : ℝ := 1 - ρ * (4 * (t : ℝ) * (1 - (t : ℝ)))

theorem hat_aux (t : unitInterval) :
    0 ≤ 4 * (t : ℝ) * (1 - (t : ℝ)) ∧ 4 * (t : ℝ) * (1 - (t : ℝ)) ≤ 1 := by
  have h0 := t.2.1
  have h1 := t.2.2
  constructor
  · nlinarith
  · nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]

theorem hatProf_pos {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (t : unitInterval) : 0 < hatProf ρ t := by
  obtain ⟨h0, h1⟩ := hat_aux t
  unfold hatProf
  nlinarith

theorem hatProf_le_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (t : unitInterval) : hatProf ρ t ≤ 1 := by
  obtain ⟨h0, h1⟩ := hat_aux t
  unfold hatProf
  nlinarith

theorem hatProf_continuous (ρ : ℝ) : Continuous (hatProf ρ) := by
  unfold hatProf
  fun_prop

theorem hatProf_eq_one_iff {ρ : ℝ} (hρ : 0 < ρ) (t : unitInterval) :
    hatProf ρ t = 1 ↔ t = 0 ∨ t = 1 := by
  constructor
  · intro h
    unfold hatProf at h
    have h2 : ρ * (4 * (t : ℝ) * (1 - (t : ℝ))) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h' | h'
    · exact absurd h' hρ.ne'
    · have h3 : (t : ℝ) * (1 - (t : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h'' | h''
      · left
        exact Subtype.ext h''
      · right
        apply Subtype.ext
        simp only [Set.Icc.coe_one]
        linarith
  · rintro (rfl | rfl) <;> simp [hatProf]

/-- The parallel arc in the complex disk chart. -/
def hatDisk (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (η : C(unitInterval, Circle)) :
    C(unitInterval, GenusTwo.Disk) where
  toFun t := ⟨(hatProf ρ t : ℂ) * ((η t : Circle) : ℂ), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Circle.norm_coe,
      mul_one, Real.norm_eq_abs, abs_of_pos (hatProf_pos hρ0 hρ t)]
    exact hatProf_le_one hρ0 t⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hη : Continuous fun t ↦ ((η t : Circle) : ℂ) :=
      continuous_subtype_val.comp η.continuous
    exact (Complex.continuous_ofReal.comp (hatProf_continuous ρ)).mul hη

theorem hatDisk_norm (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (η : C(unitInterval, Circle))
    (t : unitInterval) : ‖(hatDisk ρ hρ0 hρ η t).1‖ = hatProf ρ t := by
  change ‖(hatProf ρ t : ℂ) * ((η t : Circle) : ℂ)‖ = _
  rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs,
    abs_of_pos (hatProf_pos hρ0 hρ t)]

theorem hatDisk_injective (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {η : C(unitInterval, Circle)}
    (hη : Function.Injective η) : Function.Injective (hatDisk ρ hρ0 hρ η) := by
  intro s t h
  have hn : hatProf ρ s = hatProf ρ t := by
    rw [← hatDisk_norm ρ hρ0 hρ η s, ← hatDisk_norm ρ hρ0 hρ η t, h]
  have h1 : (hatProf ρ s : ℂ) * ((η s : Circle) : ℂ) = (hatProf ρ t : ℂ) * ((η t : Circle) : ℂ) :=
    congrArg Subtype.val h
  rw [hn] at h1
  have hne : (hatProf ρ t : ℂ) ≠ 0 := by
    exact_mod_cast (hatProf_pos hρ0 hρ t).ne'
  have h2 : ((η s : Circle) : ℂ) = ((η t : Circle) : ℂ) := mul_left_cancel₀ hne h1
  exact hη (Subtype.ext h2)

theorem hatDisk_dist (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (η : C(unitInterval, Circle))
    (t : unitInterval) :
    dist (hatDisk ρ hρ0 hρ η t) (GenusTwo.boundaryPoint (η t)) ≤ ρ := by
  rw [Subtype.dist_eq, dist_eq_norm]
  change ‖(hatProf ρ t : ℂ) * ((η t : Circle) : ℂ) - ((η t : Circle) : ℂ)‖ ≤ ρ
  have : (hatProf ρ t : ℂ) * ((η t : Circle) : ℂ) - ((η t : Circle) : ℂ) =
      ((hatProf ρ t - 1 : ℝ) : ℂ) * ((η t : Circle) : ℂ) := by
    push_cast
    ring
  rw [this, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs]
  obtain ⟨h0, h1⟩ := hat_aux t
  unfold hatProf
  rw [abs_le]
  constructor <;> nlinarith

/-- A proper arc of the disk chart of `D`, parallel to an embedded boundary interval `β` and
contained in any prescribed open neighbourhood of `β`. -/
theorem exists_parallel_arc {D : Set Space} (P : DiskPatch D) {β : C(unitInterval, Space)}
    (hβ : Function.Injective β) (hβD : Set.range β ⊆ frontier D) {O : Set Space}
    (hO : IsOpen O) (hβO : Set.range β ⊆ O) :
    ∃ γ : C(unitInterval, GenusTwo.Disk), Function.Injective γ ∧
      (∀ t, ‖(γ t).1‖ = 1 ↔ t = 0 ∨ t = 1) ∧
      (DiskArc.Patch.patchCoordinates P).map (γ 0) = β 0 ∧
      (DiskArc.Patch.patchCoordinates P).map (γ 1) = β 1 ∧
      ∀ t, (DiskArc.Patch.patchCoordinates P).map (γ t) ∈ O := by
  classical
  set q := DiskArc.Patch.patchCoordinates P with hq
  let H := bdryHomeo P
  let η : C(unitInterval, Circle) :=
    ⟨fun t ↦ H.symm ⟨β t, hβD ⟨t, rfl⟩⟩, H.symm.continuous.comp (β.continuous.subtype_mk _)⟩
  have hcη : ∀ t, bdryCircle P (η t) = β t := by
    intro t
    have h := H.apply_symm_apply ⟨β t, hβD ⟨t, rfl⟩⟩
    have h2 := congrArg Subtype.val h
    rw [bdryHomeo_val] at h2
    exact h2
  have hηinj : Function.Injective η := fun s t h ↦ hβ (by rw [← hcη s, ← hcη t, h])
  have hqb : ∀ z : Circle, q.map (GenusTwo.boundaryPoint z) = bdryCircle P z := fun z ↦ rfl
  -- the compact boundary arc in the disk and the open set pulled back by the chart
  set Jset : Set GenusTwo.Disk := Set.range fun t ↦ GenusTwo.boundaryPoint (η t) with hJ
  have hJc : IsCompact Jset :=
    isCompact_range (GenusTwoPreimages.disk_boundaryPoint_continuous.comp η.continuous)
  have hGo : IsOpen (q.map ⁻¹' O) := hO.preimage q.map.continuous
  have hJG : Jset ⊆ q.map ⁻¹' O := by
    rintro _ ⟨t, rfl⟩
    show q.map (GenusTwo.boundaryPoint (η t)) ∈ O
    rw [hqb, hcη]
    exact hβO ⟨t, rfl⟩
  obtain ⟨ε, hε, hth⟩ := hJc.exists_thickening_subset_open hGo hJG
  set ρ : ℝ := min (1 / 2) (ε / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by linarith)
  have hρ1 : ρ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hρε : ρ < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨hatDisk ρ hρ0.le hρ1 η, hatDisk_injective ρ hρ0.le hρ1 hηinj, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [hatDisk_norm]
    exact hatProf_eq_one_iff hρ0 t
  · have h0 : hatDisk ρ hρ0.le hρ1 η 0 = GenusTwo.boundaryPoint (η 0) := by
      apply Subtype.ext
      change (hatProf ρ 0 : ℂ) * ((η 0 : Circle) : ℂ) = ((η 0 : Circle) : ℂ)
      rw [(hatProf_eq_one_iff hρ0 0).mpr (Or.inl rfl)]
      simp
    rw [h0, hqb, hcη]
  · have h1 : hatDisk ρ hρ0.le hρ1 η 1 = GenusTwo.boundaryPoint (η 1) := by
      apply Subtype.ext
      change (hatProf ρ 1 : ℂ) * ((η 1 : Circle) : ℂ) = ((η 1 : Circle) : ℂ)
      rw [(hatProf_eq_one_iff hρ0 1).mpr (Or.inr rfl)]
      simp
    rw [h1, hqb, hcη]
  · intro t
    have hmem : hatDisk ρ hρ0.le hρ1 η t ∈ Metric.thickening ε Jset := by
      rw [Metric.mem_thickening_iff]
      exact ⟨GenusTwo.boundaryPoint (η t), ⟨t, rfl⟩,
        lt_of_le_of_lt (hatDisk_dist ρ hρ0.le hρ1 η t) hρε⟩
    exact hth hmem

end Topo.PLBigonSurgery
