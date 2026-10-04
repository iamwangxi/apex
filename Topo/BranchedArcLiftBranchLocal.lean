import Topo.BranchedArcLiftWedge

/-! Square charts force sheet exchange on a local meridian. These are
consequences of Cover, not additional monodromy inputs. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoCoverInputs

variable {C : Cover} {w : GenusTwo.Space} {b : Sphere} (A : BranchChart C.p w b)

def BranchChart.liftCoordinate (z : ℂ) : GenusTwo.Space := (A.source.symm z).1

def BranchChart.baseCoordinate (z : ℂ) : Sphere := (A.target.symm z).1

theorem BranchChart.liftCoordinate_continuous : Continuous A.liftCoordinate :=
  continuous_subtype_val.comp A.source.symm.continuous

theorem BranchChart.baseCoordinate_continuous : Continuous A.baseCoordinate :=
  continuous_subtype_val.comp A.target.symm.continuous

theorem BranchChart.liftCoordinate_injective : Function.Injective A.liftCoordinate :=
  Subtype.val_injective.comp A.source.symm.injective

theorem BranchChart.baseCoordinate_injective : Function.Injective A.baseCoordinate :=
  Subtype.val_injective.comp A.target.symm.injective

@[simp] theorem BranchChart.liftCoordinate_zero : A.liftCoordinate 0 = w := by
  have h : A.source.symm 0 = ⟨w, A.contains_w⟩ :=
    A.source.symm_apply_eq.mpr A.center_source.symm
  exact congrArg Subtype.val h

@[simp] theorem BranchChart.baseCoordinate_zero : A.baseCoordinate 0 = b := by
  have h : A.target.symm 0 = ⟨b, A.contains_b⟩ :=
    A.target.symm_apply_eq.mpr A.center_target.symm
  exact congrArg Subtype.val h

theorem BranchChart.coordinate_square (z : ℂ) :
    C.p (A.liftCoordinate z) = A.baseCoordinate (z ^ 2) := by
  have h := A.square (A.source.symm z)
  rw [Homeomorph.apply_symm_apply] at h
  have he : (⟨C.p (A.liftCoordinate z), A.maps (A.source.symm z).2⟩ : A.downstairs) =
      A.target.symm (z ^ 2) := A.target.eq_symm_apply.mpr h
  exact congrArg Subtype.val he

/-- The global deck involution is exactly negation in every square chart. -/
theorem BranchChart.deck_coordinate (hb : b ∈ MarkedSphere.marks) (z : ℂ) :
    C.deck (A.liftCoordinate z) = A.liftCoordinate (-z) := by
  have hp : C.p (A.liftCoordinate z) = C.p (A.liftCoordinate (-z)) := by
    rw [A.coordinate_square, A.coordinate_square, neg_sq]
  rcases (C.fibers _ _).mp hp with he | he
  · have hz : -z = z := A.liftCoordinate_injective he
    have hz0 : z = 0 := by
      have h : (2 : ℂ) * z = 0 := by linear_combination -hz
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    subst z
    simp only [neg_zero, A.liftCoordinate_zero]
    apply (C.fixed_iff _).mpr
    have hpw : C.p w = b := by simpa using A.coordinate_square 0
    rwa [hpw]
  · exact he.symm

/-- No other mark can occur in the target of a square chart. -/
theorem BranchChart.baseCoordinate_mark_iff (hb : b ∈ MarkedSphere.marks) (z : ℂ) :
    A.baseCoordinate z ∈ MarkedSphere.marks ↔ z = 0 := by
  constructor
  · intro hm
    obtain ⟨x, hx⟩ := (Complex.isOpenQuotientMap_pow 2).surjective z
    have hfix : C.deck (A.liftCoordinate x) = A.liftCoordinate x :=
      (C.fixed_iff _).mpr (by simpa only [A.coordinate_square, hx] using hm)
    rw [A.deck_coordinate hb] at hfix
    have hn : -x = x := A.liftCoordinate_injective hfix
    have hx0 : x = 0 := by
      have h : (2 : ℂ) * x = 0 := by linear_combination -hn
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    simpa only [hx0, zero_pow (by decide : 2 ≠ 0)] using hx.symm
  · rintro rfl
    simpa only [A.baseCoordinate_zero] using hb

/-- A local meridian path closes downstairs and swaps sheets upstairs. -/
def BranchChart.meridianLift (t : unitInterval) : GenusTwo.Space :=
  A.liftCoordinate (Circle.exp (Real.pi * (t : ℝ)))

def BranchChart.meridian (t : unitInterval) : Sphere := C.p (A.meridianLift t)

theorem BranchChart.meridianLift_continuous : Continuous A.meridianLift := by
  apply A.liftCoordinate_continuous.comp
  apply continuous_subtype_val.comp
  exact Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)

theorem BranchChart.meridian_avoids (hb : b ∈ MarkedSphere.marks) (t : unitInterval) :
    A.meridian t ∉ MarkedSphere.marks := by
  rw [BranchChart.meridian, BranchChart.meridianLift, A.coordinate_square,
    A.baseCoordinate_mark_iff hb]
  exact pow_ne_zero 2 (Circle.coe_ne_zero _)

theorem BranchChart.meridian_sheet_swap (hb : b ∈ MarkedSphere.marks) :
    A.meridianLift 1 = C.deck (A.meridianLift 0) ∧
      A.meridianLift 1 ≠ A.meridianLift 0 ∧ A.meridian 1 = A.meridian 0 := by
  have h0 : A.meridianLift 0 = A.liftCoordinate 1 := by
    simp [BranchChart.meridianLift]
  have h1 : A.meridianLift 1 = A.liftCoordinate (-1) := by
    simp [BranchChart.meridianLift, Circle.coe_exp, Complex.exp_pi_mul_I]
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, h1, A.deck_coordinate hb]
  · rw [h0, h1]
    intro he
    have h := A.liftCoordinate_injective he
    norm_num at h
  · change C.p (A.meridianLift 1) = C.p (A.meridianLift 0)
    rw [h0, h1, A.coordinate_square, A.coordinate_square]
    norm_num

end Topo.GenusTwoCoverInputs
