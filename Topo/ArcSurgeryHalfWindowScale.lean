import Topo.ArcSurgeryHalfWindowFold

/-! Shrink and reflect the explicit half disk to the recognized side. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery.HalfWindow
open ClassicalInputs Topo.PLBigonSurgery

def height (positive : Bool) (z : ℂ) : ℝ := if positive then z.im else -z.im

def scaledComplex (positive : Bool) (z : ℂ) : ℂ :=
  (1 / 2 : ℝ) • (if positive then z else star z)

theorem scaledComplex_norm (positive : Bool) (z : ℂ) :
    ‖scaledComplex positive z‖ = ‖z‖ / 2 := by
  cases positive <;> simp [scaledComplex, div_eq_mul_inv, mul_comm]

theorem scaledComplex_height (positive : Bool) (z : ℂ) :
    height positive (scaledComplex positive z) = z.im / 2 := by
  cases positive <;> simp [scaledComplex, height] <;> ring

@[simp] theorem scaledComplex_re (positive : Bool) (z : ℂ) :
    (scaledComplex positive z).re = z.re / 2 := by
  cases positive <;> simp [scaledComplex] <;> ring

def scaledDisk (positive : Bool) : C(GenusTwo.Disk, GenusTwo.Disk) :=
  ⟨fun z ↦ ⟨scaledComplex positive z.1, by
    apply mem_closedBall_zero_iff.mpr
    rw [scaledComplex_norm]
    have hz := mem_closedBall_zero_iff.mp z.2
    linarith⟩, by
    apply Continuous.subtype_mk
    unfold scaledComplex
    cases positive <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop⟩

theorem scaledDisk_injective (positive : Bool) : Function.Injective (scaledDisk positive) := by
  intro z w he
  have hr := congrArg (fun u : GenusTwo.Disk ↦ u.1.re) he
  have hi := congrArg (fun u : GenusTwo.Disk ↦ height positive u.1) he
  change (scaledComplex positive z.1).re = (scaledComplex positive w.1).re at hr
  change height positive (scaledComplex positive z.1) =
    height positive (scaledComplex positive w.1) at hi
  rw [scaledComplex_re, scaledComplex_re] at hr
  rw [scaledComplex_height, scaledComplex_height] at hi
  exact Subtype.ext (Complex.ext (by linarith) (by linarith))

def halfEmbedding (positive : Bool) : C(GenusTwo.Disk, GenusTwo.Disk) :=
  (scaledDisk positive).comp foldDisk

theorem halfEmbedding_injective (positive : Bool) : Function.Injective (halfEmbedding positive) :=
  (scaledDisk_injective positive).comp foldDisk_injective

theorem halfEmbedding_norm (positive : Bool) (z : GenusTwo.Disk) :
    ‖(halfEmbedding positive z).1‖ = ‖(foldDisk z).1‖ / 2 :=
  scaledComplex_norm positive _

theorem halfEmbedding_height (positive : Bool) (z : GenusTwo.Disk) :
    height positive (halfEmbedding positive z).1 = (foldDisk z).1.im / 2 :=
  scaledComplex_height positive _

def closedHalf (positive : Bool) : Set GenusTwo.Disk :=
  {z | ‖z.1‖ ≤ 1 / 2 ∧ 0 ≤ height positive z.1}

def openHalf (positive : Bool) : Set GenusTwo.Disk :=
  {z | ‖z.1‖ < 1 / 2 ∧ 0 < height positive z.1}

def unscaledComplex (positive : Bool) (z : ℂ) : ℂ :=
  (2 : ℝ) • (if positive then z else star z)

theorem unscaledComplex_norm (positive : Bool) (z : ℂ) :
    ‖unscaledComplex positive z‖ = 2 * ‖z‖ := by
  cases positive <;> simp [unscaledComplex, norm_smul]

theorem unscaledComplex_im (positive : Bool) (z : ℂ) :
    (unscaledComplex positive z).im = 2 * height positive z := by
  cases positive <;> simp [unscaledComplex, height] <;> ring

theorem scaled_unscaled (positive : Bool) (z : ℂ) :
    scaledComplex positive (unscaledComplex positive z) = z := by
  cases positive <;> simp [scaledComplex, unscaledComplex, smul_smul]

theorem halfEmbedding_range (positive : Bool) : Set.range (halfEmbedding positive) =
    closedHalf positive := by
  apply Set.Subset.antisymm
  · rintro z ⟨w, rfl⟩
    rw [closedHalf, Set.mem_setOf_eq, halfEmbedding_norm, halfEmbedding_height]
    obtain ⟨hn, hi⟩ := fold_bounds w
    change ‖(foldDisk w).1‖ ≤ 1 at hn
    change 0 ≤ (foldDisk w).1.im at hi
    exact ⟨by linarith, by linarith⟩
  · intro z hz
    let u : GenusTwo.Disk := ⟨unscaledComplex positive z.1, by
      apply mem_closedBall_zero_iff.mpr
      rw [unscaledComplex_norm]
      linarith [hz.1]⟩
    have hu : u ∈ Set.range foldDisk := by
      rw [foldDisk_range]
      change 0 ≤ (unscaledComplex positive z.1).im
      rw [unscaledComplex_im]
      linarith [hz.2]
    obtain ⟨w, hw⟩ := hu
    refine ⟨w, ?_⟩
    change scaledDisk positive (foldDisk w) = z
    rw [hw]
    exact Subtype.ext (scaled_unscaled positive z.1)

theorem halfEmbedding_inside_iff (positive : Bool) (z : GenusTwo.Disk) :
    ‖z.1‖ < 1 ↔ halfEmbedding positive z ∈ openHalf positive := by
  rw [foldDisk_inside_iff, openHalf, Set.mem_setOf_eq,
    halfEmbedding_norm, halfEmbedding_height]
  constructor <;> rintro ⟨hn, hi⟩ <;> constructor <;> linarith

theorem halfEmbedding_inside_image (positive : Bool) :
    halfEmbedding positive '' SurfaceCurves.diskInterior = openHalf positive := by
  apply Set.Subset.antisymm
  · rintro z ⟨w, hw, rfl⟩
    exact (halfEmbedding_inside_iff positive w).mp hw
  · intro z hz
    have hc : z ∈ closedHalf positive := ⟨hz.1.le, hz.2.le⟩
    obtain ⟨w, hw⟩ := halfEmbedding_range positive ▸ hc
    exact ⟨w, (halfEmbedding_inside_iff positive w).mpr (hw.symm ▸ hz), hw⟩

end Topo.MarkedSphere.HatcherSurgery.HalfWindow
