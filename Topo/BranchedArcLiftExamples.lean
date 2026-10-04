import Topo.BranchedArcLiftBranchLocal
import Topo.BranchedArcLiftCircleConnectivity
import Topo.ClassicalInputExamples

/-! Sanity checks use the actual quarter arc and an explicitly constructed
local loop in each square chart. They do not claim to construct CoverExists. -/
noncomputable section
open Set Topology

namespace Topo.BranchedArcLiftExamples
open GenusTwoCoverInputs GenusTwoPreimages

/-- Two points on the unit circle cannot be distinct and sum to 2. -/
private theorem shifted_square_injective :
    Function.Injective (fun z : Circle ↦ ((z : ℂ) - 1) ^ 2) := by
  intro z w he
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · apply Circle.coe_injective
    linear_combination h
  · have hr : (z : ℂ).re + (w : ℂ).re = 2 := by
      have hh := congrArg Complex.re h
      simp only [Complex.sub_re, Complex.one_re, Complex.neg_re] at hh
      linarith
    have hzB := Complex.abs_re_le_norm (z : ℂ)
    have hwB := Complex.abs_re_le_norm (w : ℂ)
    rw [Circle.norm_coe, abs_le] at hzB hwB
    have hz1 : (z : ℂ).re = 1 := by linarith
    have hw1 : (w : ℂ).re = 1 := by linarith
    have hzN : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe z
    have hwN : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe w
    rw [hz1] at hzN
    rw [hw1] at hwN
    have hzi : (z : ℂ).im = 0 := by nlinarith
    have hwi : (w : ℂ).im = 0 := by nlinarith
    exact Circle.coe_injective (Complex.ext (hz1.trans hw1.symm) (hzi.trans hwi.symm))

/-- A literal loop in the actual sphere: the image of (z-1)² under the
branch target chart. It is injective and meets exactly its base mark. -/
def localLoopParam {C : Cover} {w : GenusTwo.Space} {b : Sphere}
    (A : BranchChart C.p w b) (z : Circle) : Sphere :=
  A.baseCoordinate (((z : ℂ) - 1) ^ 2)

def localLoopWitness {C : Cover} {w : GenusTwo.Space} {b : Sphere}
    (A : BranchChart C.p w b) (j : MarkedSphere.Mark) (hb : b = MarkedSphere.mark j) :
    MarkedSphere.CircleWitness (Set.range (localLoopParam A)) where
  base := j
  param := localLoopParam A
  continuous := by
    apply A.baseCoordinate_continuous.comp
    fun_prop
  injective := A.baseCoordinate_injective.comp shifted_square_injective
  image := rfl
  based := by simp [localLoopParam, hb]
  avoids z hz := by
    intro hm
    have hbM : b ∈ MarkedSphere.marks := ⟨j, hb.symm⟩
    have he := (A.baseCoordinate_mark_iff hbM _).mp hm
    have he' : (z : ℂ) - 1 = 0 := by
      by_contra hn
      exact pow_ne_zero 2 hn he
    exact hz (Circle.coe_injective (sub_eq_zero.mp he'))

/-- An actual upstairs embedded circle inside the branch chart. -/
def localFirstCircle {C : Cover} {w : GenusTwo.Space} {b : Sphere}
    (A : BranchChart C.p w b) : C(Circle, GenusTwo.Space) :=
  ⟨fun z ↦ A.liftCoordinate ((z : ℂ) - 1), by
    apply A.liftCoordinate_continuous.comp
    fun_prop⟩

/-- Explicit local square calculation, not a preimage classification input. -/
theorem localFirstCircle_over {C : Cover} {w : GenusTwo.Space} {b : Sphere}
    (A : BranchChart C.p w b) (z : Circle) :
    C.p (localFirstCircle A z) = localLoopParam A z := A.coordinate_square _

theorem localLoop_wedge (C : Cover) (hL : UnbranchedHomotopyLifting)
    (j : MarkedSphere.Mark) :
    ∃ Z : Set Sphere, Nonempty (MarkedSphere.CircleWitness Z) ∧
      Nonempty (WedgeWitness (C.p ⁻¹' Z)) ∧
      ¬ Nonempty (SurfaceCurves.CircleWitness (C.p ⁻¹' Z)) := by
  obtain ⟨w, _, ⟨A⟩⟩ := C.ramified j
  let a := localLoopWitness A j rfl
  exact ⟨_, ⟨a⟩, loop_preimage_wedge C hL a, loop_preimage_not_circle C hL a⟩

/-- Every existing branch chart exhibits genuine sheet exchange. -/
theorem meridian_swaps_at_each_mark (C : Cover) (j : MarkedSphere.Mark) :
    ∃ w, ∃ A : BranchChart C.p w (MarkedSphere.mark j),
      A.meridianLift 1 = C.deck (A.meridianLift 0) ∧
      A.meridianLift 1 ≠ A.meridianLift 0 ∧ A.meridian 1 = A.meridian 0 := by
  obtain ⟨w, _, ⟨A⟩⟩ := C.ramified j
  exact ⟨w, A, A.meridian_sheet_swap ⟨j, rfl⟩⟩

/-- SixMarkedSphereArcs/ClassicalSurfaceInputs's actual arc from mark 0 to mark 1, rather than an arbitrary
assumed segment or an endpoint-pair combinatorial surrogate. -/
theorem actual_quarter_circle (C : Cover) (hL : UnbranchedHomotopyLifting) :
    Nonempty (SurfaceCurves.CircleWitness (C.p ⁻¹' Set.range ClassicalInputs.quarterParam)) :=
  nonloop_preimage_circle C hL ClassicalInputs.quarterWitness

theorem actual_quarter_nonseparating (C : Cover)
    (hA : GenusTwoSphereClassical.ArcComplement) :
    ¬ SurfaceCurves.Separates (C.p ⁻¹' Set.range ClassicalInputs.quarterParam) :=
  nonloop_preimage_nonseparating C hA ClassicalInputs.quarterWitness

/-- Endpoint order reversal has exactly the same full preimage. -/
theorem full_preimage_reversal (C : Cover) {Z : Set Sphere}
    (a : MarkedSphere.SegmentWitness Z) :
    C.p ⁻¹' Set.range (a.param ∘ unitInterval.symm) = C.p ⁻¹' Z := by
  congr 1
  rw [Set.range_comp, Set.range_eq_univ.mpr unitInterval.symm_bijective.surjective,
    Set.image_univ, a.image]

end Topo.BranchedArcLiftExamples
