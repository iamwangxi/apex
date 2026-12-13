import Topo.ArcSurgeryNonloopWindows

/-! Algebraic uniqueness and actual square charts for continuous radial graphs. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.Nonloop
open ClassicalInputs Topo.PLBigonSurgery JointMinimalPosition HalfWindow

theorem radialPoint_direction {z z' : Circle} {d d' : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (hd'0 : 0 ≤ d') (hd'1 : d' < 1)
    (he : radialPoint z d hd0 hd1 = radialPoint z' d' hd'0 hd'1) : z = z' := by
  have hn := congrArg (fun u : GenusTwo.Disk ↦ ‖u.1‖) he
  rw [radialPoint_norm, radialPoint_norm] at hn
  have hd : d = d' := by linarith
  have hc := congrArg Subtype.val he
  change ((1 - d : ℝ) : ℂ) * (z : ℂ) = ((1 - d' : ℝ) : ℂ) * (z' : ℂ) at hc
  rw [hd] at hc
  have hp : ((1 - d' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hd'1).ne'
  exact Subtype.ext (mul_left_cancel₀ hp hc)

theorem radialPoint_mem_fiber_iff {E : Set Space} (P : DiskPatch E)
    (z z' : Circle) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d < 1) :
    (DiskArc.Patch.patchCoordinates P).map (radialPoint z d hd0 hd1) ∈
      Set.range (radialFiber P z') ↔ z = z' := by
  constructor
  · rintro ⟨t, ht⟩
    have he := (DiskArc.Patch.patchCoordinates P).injective ht
    have hn := congrArg (fun u : GenusTwo.Disk ↦ ‖u.1‖) he
    rw [fiberDisk_norm, radialPoint_norm] at hn
    have htd : (t : ℝ) = d := by linarith
    have hc := congrArg Subtype.val he
    change ((1 - (t : ℝ) : ℝ) : ℂ) * (z' : ℂ) =
      ((1 - d : ℝ) : ℂ) * (z : ℂ) at hc
    rw [htd] at hc
    have hp : ((1 - d : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr hd1).ne'
    exact (Subtype.ext (mul_left_cancel₀ hp hc)).symm
  · intro he
    subst z'
    refine ⟨⟨d, hd0, hd1.le⟩, ?_⟩
    apply congrArg (DiskArc.Patch.patchCoordinates P).map
    apply Subtype.ext
    rfl

def radialGraph {E : Set Space} (P : DiskPatch E) (η : C(unitInterval, Circle))
    (δ : C(unitInterval, ℝ)) (hδ0 : ∀ s, 0 ≤ δ s) (hδ1 : ∀ s, δ s < 1) :
    C(unitInterval, Space) :=
  (DiskArc.Patch.patchCoordinates P).map.comp
    ⟨fun s ↦ radialPoint (η s) (δ s) (hδ0 s) (hδ1 s), by
      apply Continuous.subtype_mk
      change Continuous (fun s ↦ ((1 - δ s : ℝ) : ℂ) * (η s : ℂ))
      exact (Complex.continuous_ofReal.comp (continuous_const.sub δ.continuous)).mul
        (continuous_subtype_val.comp η.continuous)⟩

theorem radialGraph_injective {E : Set Space} (P : DiskPatch E)
    (η : C(unitInterval, Circle)) (hη : Function.Injective η)
    (δ : C(unitInterval, ℝ)) (hδ0 : ∀ s, 0 ≤ δ s) (hδ1 : ∀ s, δ s < 1) :
    Function.Injective (radialGraph P η δ hδ0 hδ1) := by
  intro s t he
  exact hη (radialPoint_direction (hδ0 s) (hδ1 s) (hδ0 t) (hδ1 t)
    ((DiskArc.Patch.patchCoordinates P).injective he))

/-- A radial graph meets each radial fiber in at most one physical point. -/
theorem radialGraph_fiber_crossing {E : Set Space} (P : DiskPatch E)
    (η : C(unitInterval, Circle)) (hη : Function.Injective η)
    (δ : C(unitInterval, ℝ)) (hδ0 : ∀ s, 0 ≤ δ s) (hδ1 : ∀ s, δ s < 1)
    (s : unitInterval) :
    Set.range (radialGraph P η δ hδ0 hδ1) ∩ Set.range (radialFiber P (η s)) =
      {radialGraph P η δ hδ0 hδ1 s} := by
  apply Set.Subset.antisymm
  · rintro x ⟨⟨t, rfl⟩, hx⟩
    have ht : t = s := hη ((radialPoint_mem_fiber_iff P (η t) (η s)
      (δ t) (hδ0 t) (hδ1 t)).mp hx)
    exact Set.mem_singleton_iff.mpr (ht ▸ rfl)
  · rintro x rfl
    exact ⟨Set.mem_range_self s,
      (radialPoint_mem_fiber_iff P (η s) (η s) (δ s) (hδ0 s) (hδ1 s)).mpr rfl⟩

def shellDepth (δ : C(unitInterval, ℝ)) (u : Rectangle) : ℝ :=
  δ u.1 * (1 + ((u.2 : ℝ) - 1 / 2))

theorem shellDepth_bounds (δ : C(unitInterval, ℝ))
    (hδ0 : ∀ s, 0 ≤ δ s) (hδh : ∀ s, δ s ≤ 1 / 2) (u : Rectangle) :
    0 ≤ shellDepth δ u ∧ shellDepth δ u < 1 := by
  have hv : 1 / 2 ≤ 1 + ((u.2 : ℝ) - 1 / 2) ∧
      1 + ((u.2 : ℝ) - 1 / 2) ≤ 3 / 2 := by constructor <;> linarith [u.2.2.1, u.2.2.2]
  unfold shellDepth
  constructor
  · exact mul_nonneg (hδ0 u.1) (by linarith)
  · have hb := mul_le_mul (hδh u.1) hv.2 (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith

def radialShell {E : Set Space} (P : DiskPatch E) (η : C(unitInterval, Circle))
    (δ : C(unitInterval, ℝ)) (hδ0 : ∀ s, 0 ≤ δ s) (hδh : ∀ s, δ s ≤ 1 / 2) :
    C(Rectangle, Space) :=
  (DiskArc.Patch.patchCoordinates P).map.comp
    ⟨fun u ↦ radialPoint (η u.1) (shellDepth δ u) (shellDepth_bounds δ hδ0 hδh u).1
      (shellDepth_bounds δ hδ0 hδh u).2, by
      apply Continuous.subtype_mk
      change Continuous (fun u : Rectangle ↦
        ((1 - shellDepth δ u : ℝ) : ℂ) * (η u.1 : ℂ))
      have hd : Continuous (shellDepth δ) := by unfold shellDepth; fun_prop
      exact (Complex.continuous_ofReal.comp (continuous_const.sub hd)).mul
        (continuous_subtype_val.comp (η.continuous.comp continuous_fst))⟩

theorem radialShell_mid {E : Set Space} (P : DiskPatch E)
    (η : C(unitInterval, Circle)) (δ : C(unitInterval, ℝ))
    (hδ0 : ∀ s, 0 ≤ δ s) (hδh : ∀ s, δ s ≤ 1 / 2) (s : unitInterval) :
    radialShell P η δ hδ0 hδh (s, mid) =
      radialGraph P η δ hδ0 (fun t ↦ (hδh t).trans_lt (by norm_num)) s := by
  apply congrArg (DiskArc.Patch.patchCoordinates P).map
  apply Subtype.ext
  simp [radialPoint, shellDepth, mid]

end Topo.MarkedSphere.HatcherSurgery.Nonloop
