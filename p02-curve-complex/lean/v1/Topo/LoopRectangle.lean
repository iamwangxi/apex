import Topo.SphereBigon
import Mathlib.Topology.Separation.Hausdorff

/-! Descent of an exhibited pinched rectangle to a based-circle homotopy.
This proves the analytic/descent step; rectangle existence is not supplied. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs
open MarkedSphere

def circleCut (s : unitInterval) : Circle :=
  AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (s.1 : AddCircle (1 : ℝ))

def circleSection (z : Circle) : unitInterval :=
  let s := AddCircle.equivIco (1 : ℝ) 0
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z)
  ⟨s.1, s.2.1, by simpa using s.2.2.le⟩

@[simp] theorem circleCut_zero : circleCut 0 = 1 := by
  simp [circleCut, AddCircle.homeomorphCircle_apply]

@[simp] theorem circleCut_one : circleCut 1 = 1 := by
  change AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    ((1 : ℝ) : AddCircle (1 : ℝ)) = 1
  rw [AddCircle.coe_period]
  simp [AddCircle.homeomorphCircle_apply]

theorem circleCut_continuous : Continuous circleCut :=
  (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
    ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val)

@[simp] theorem circleCut_section (z : Circle) : circleCut (circleSection z) = z := by
  unfold circleCut circleSection
  rw [AddCircle.coe_equivIco, Homeomorph.apply_symm_apply]

theorem circleSection_cut {s : unitInterval} (hs : s ≠ 1) :
    circleSection (circleCut s) = s := by
  apply Subtype.ext
  change ((AddCircle.equivIco (1 : ℝ) 0
    ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
        (s.1 : AddCircle (1 : ℝ))))) : ℝ) = s.1
  rw [Homeomorph.symm_apply_apply]
  have ht : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 (fun he ↦ hs (Subtype.ext he))
  have he := AddCircle.equivIco_coe_eq (p := (1 : ℝ)) (a := 0)
    (x := s.1) (show s.1 ∈ Set.Ico 0 (0 + 1) by simpa using And.intro s.2.1 ht)
  exact congrArg Subtype.val he

@[simp] theorem circleSection_one : circleSection 1 = 0 := by
  rw [← circleCut_zero]
  exact circleSection_cut (by norm_num)

/-- A square whose vertical sides collapse to the common marked base point,
whose horizontal sides follow the actual circles, and whose image lies in the
closed mixed region. No isotopy, marking count, or Legal conclusion is a field. -/
structure LoopRectangle (Z Z' U : Set Space) where
  left : CircleWitness Z
  right : CircleWitness Z'
  same_base : left.base = right.base
  filling : C(unitInterval × unitInterval, Space)
  source : ∀ s, filling (s, 0) = left.param (circleCut s)
  target : ∀ s, filling (s, 1) = right.param (circleCut s)
  left_fixed : ∀ t, filling (0, t) = mark left.base
  right_fixed : ∀ t, filling (1, t) = mark left.base
  range_closed : ∀ s t, filling (s, t) ∈ closure U

namespace LoopRectangle
variable {Z Z' U : Set Space} (W : LoopRectangle Z Z' U)

def descended : Circle × unitInterval → Space :=
  fun p ↦ W.filling (circleSection p.1, p.2)

theorem descended_cut (s t : unitInterval) :
    W.descended (circleCut s, t) = W.filling (s, t) := by
  by_cases hs : s = 1
  · subst s
    simp [descended, W.left_fixed, W.right_fixed]
  · simp only [descended, circleSection_cut hs]

/-- Joint continuity follows through a compact quotient map; no continuity
is falsely asserted for the half-open section at the circle base point. -/
theorem descended_continuous : Continuous W.descended := by
  let q : unitInterval × unitInterval → Circle × unitInterval :=
    fun p ↦ (circleCut p.1, p.2)
  have hq : Continuous q := (circleCut_continuous.comp continuous_fst).prodMk continuous_snd
  have hsurj : Function.Surjective q := by
    intro p
    exact ⟨(circleSection p.1, p.2), Prod.ext (circleCut_section _) rfl⟩
  have hquot := hq.isClosedMap.isQuotientMap hq hsurj
  apply hquot.continuous_iff.mpr
  have heq : W.descended ∘ q = W.filling := by
    funext p
    exact W.descended_cut p.1 p.2
  rw [heq]
  exact W.filling.continuous

theorem based_homotopy (hmarks : closure U ∩ marks = {mark W.left.base}) :
    BasedCircleHomotopy W.left W.right Set.univ := by
  refine ⟨⟨W.descended, W.descended_continuous⟩, ?_, ?_, ?_,
    fun _ _ ↦ Set.mem_univ _, ?_⟩
  · intro z
    change W.filling (circleSection z, 0) = _
    rw [W.source, circleCut_section]
  · intro z
    change W.filling (circleSection z, 1) = _
    rw [W.target, circleCut_section]
  · intro t
    simp [descended, W.left_fixed, W.left.based]
  · intro z t hx
    have hm : W.descended (z, t) ∈ closure U ∩ marks :=
      ⟨W.range_closed _ _, hx.1⟩
    rw [hmarks] at hm
    exact hx.2 hm

theorem isotopic (c4l : BasedLoopIsotopy)
    (hmarks : closure U ∩ marks = {mark W.left.base}) : AmbientIsotopic marks Z Z' :=
  c4l Z Z' W.left W.right W.same_base (W.based_homotopy hmarks)

end LoopRectangle
end Topo.ClassicalInputs
