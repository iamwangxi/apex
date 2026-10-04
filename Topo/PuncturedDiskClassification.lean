import Topo.DiskHomotopyClassification

/-! # Integer classification in the actual punctured closed unit disc -/

noncomputable section

namespace Topo.DiskArc.Geometry

abbrev PuncturedDisk := {z : ℂ // z ≠ 0 ∧ ‖z‖ ≤ 1}

def diskInclude : C(PuncturedDisk, PuncturedPlane) :=
  ⟨fun z ↦ ⟨z.1, z.2.1⟩, continuous_subtype_val.subtype_mk _⟩

def clamp (z : ℂ) : ℝ := max 1 ‖z‖

theorem clamp_pos (z : ℂ) : 0 < clamp z := lt_of_lt_of_le zero_lt_one (le_max_left _ _)

def diskRetract : C(PuncturedPlane, PuncturedDisk) where
  toFun z := ⟨z.1 / (clamp z.1 : ℂ), by
    refine ⟨div_ne_zero z.2 (Complex.ofReal_ne_zero.mpr (clamp_pos z.1).ne'), ?_⟩
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (clamp_pos z.1)]
    exact (div_le_one (clamp_pos z.1)).mpr (le_max_right _ _)⟩
  continuous_toFun := by
    have hc : Continuous (fun z : PuncturedPlane ↦ (clamp z.1 : ℂ)) := by
      unfold clamp
      fun_prop
    exact (continuous_subtype_val.div hc (fun z ↦
      Complex.ofReal_ne_zero.mpr (clamp_pos z.1).ne')).subtype_mk _

@[simp] theorem diskRetract_include (z : PuncturedDisk) : diskRetract (diskInclude z) = z := by
  apply Subtype.ext
  change z.1 / (max 1 ‖z.1‖ : ℝ) = z.1
  rw [max_eq_left z.2.2]
  simp

theorem radialSpoke_norm (n : ℤ) (t : unitInterval) : ‖radialSpoke n t‖ = radialRadius t := by
  simp only [radialSpoke, norm_radialTwist, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (radialRadius_pos t)]

def diskWindingCurve (n : ℤ) : C(unitInterval, PuncturedDisk) :=
  ⟨fun t ↦ ⟨radialSpoke n t, radialSpoke_ne_zero n t,
    by rw [radialSpoke_norm]; exact (radialRadius_bounds t).2⟩,
    (continuous_radialSpoke n).subtype_mk _⟩

def diskBoundaryPoint : PuncturedDisk := ⟨1, by norm_num⟩
def diskTargetPoint : PuncturedDisk := ⟨(1 / 4 : ℂ), by norm_num [Complex.norm_def]⟩

def diskWindingPath (n : ℤ) : Path diskBoundaryPoint diskTargetPoint where
  toContinuousMap := diskWindingCurve n
  source' := by
    apply Subtype.ext
    exact congrArg (fun z : PuncturedPlane ↦ z.1) (windingCurve_source n)
  target' := by
    apply Subtype.ext
    exact congrArg (fun z : PuncturedPlane ↦ z.1) (windingCurve_target n)

theorem puncturedDisk_path_normalform (p : Path diskBoundaryPoint diskTargetPoint) :
    ∃ n : ℤ, p.Homotopic (diskWindingPath n) := by
  let p' : Path boundaryPoint targetPoint := p.map diskInclude.continuous
  obtain ⟨n, hn⟩ := puncturedPlane_path_normalform p'
  have hd := ContinuousMap.HomotopicRel.comp_continuousMap hn diskRetract
  have hl : diskRetract.comp p'.toContinuousMap = p.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    exact diskRetract_include (p t)
  have hr : diskRetract.comp (windingPath n).toContinuousMap =
      (diskWindingPath n).toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    exact diskRetract_include (diskWindingPath n t)
  rw [hl, hr] at hd
  exact ⟨n, hd⟩

theorem puncturedDisk_classes_injective : Function.Injective
    (fun n : ℤ ↦ Path.Homotopic.Quotient.mk (diskWindingPath n)) := by
  intro n m he
  have hh := (Path.Homotopic.Quotient.exact he).map diskInclude
  have hc : (windingPath n).Homotopic (windingPath m) := hh
  exact geometric_homotopy_classes_injective (Path.Homotopic.Quotient.eq.mpr hc)

theorem puncturedDisk_classes_surjective : Function.Surjective
    (fun n : ℤ ↦ Path.Homotopic.Quotient.mk (diskWindingPath n)) := by
  intro a
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
  obtain ⟨n, hn⟩ := puncturedDisk_path_normalform p
  exact ⟨n, Path.Homotopic.Quotient.eq.mpr hn.symm⟩

def puncturedDisk_class_equiv : ℤ ≃ Path.Homotopic.Quotient diskBoundaryPoint diskTargetPoint :=
  Equiv.ofBijective (fun n ↦ Path.Homotopic.Quotient.mk (diskWindingPath n))
    ⟨puncturedDisk_classes_injective, puncturedDisk_classes_surjective⟩

end Topo.DiskArc.Geometry
