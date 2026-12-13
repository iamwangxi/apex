import Topo.JointMinimalPositionFiniteFamily
import Topo.PLBigonSurgeryRArc

/-! Concatenating the two halves of an unpushed Hatcher branch.
The possible coincidence of the two marked endpoints is retained. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.HatcherSurgery
open ClassicalInputs JointMinimalPosition

def joinedPath (f g : C(unitInterval, Space)) (hj : f 1 = g 0) :
    Path (f 0) (g 1) :=
  (Topo.PLBigonSurgery.arcPath f).trans ((Topo.PLBigonSurgery.arcPath g).cast hj rfl)

theorem joinedPath_simple {f g : C(unitInterval, Space)}
    (hf : Function.Injective f) (hg : Function.Injective g) (hj : f 1 = g 0)
    (hm : ∀ s t, f s = g t → (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1)) :
    ∀ s t, joinedPath f g hj s = joinedPath f g hj t →
      s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  intro s t h
  simp only [joinedPath, Topo.PLBigonSurgery.arcPath, Path.trans_apply, Path.cast_coe] at h
  split_ifs at h with hs ht ht
  · left
    apply Subtype.ext
    have he := congrArg Subtype.val (hf h)
    dsimp at he
    linarith
  · rcases hm _ _ h with ⟨he, he'⟩ | ⟨he, he'⟩
    · have e := congrArg Subtype.val he
      have e' := congrArg Subtype.val he'
      dsimp at e e'
      exfalso
      linarith
    · right; left
      have e := congrArg Subtype.val he
      have e' := congrArg Subtype.val he'
      dsimp at e e'
      constructor <;> apply Subtype.ext <;> simp only [Set.Icc.coe_zero, Set.Icc.coe_one] <;>
        linarith
  · rcases hm _ _ h.symm with ⟨he, he'⟩ | ⟨he, he'⟩
    · have e := congrArg Subtype.val he
      have e' := congrArg Subtype.val he'
      dsimp at e e'
      exfalso
      linarith
    · right; right
      have e := congrArg Subtype.val he
      have e' := congrArg Subtype.val he'
      dsimp at e e'
      constructor <;> apply Subtype.ext <;> simp only [Set.Icc.coe_zero, Set.Icc.coe_one] <;>
        linarith
  · left
    apply Subtype.ext
    have he := congrArg Subtype.val (hg h)
    dsimp at he
    linarith

def concatProper (p q : Mark) (f g : C(unitInterval, Space))
    (hf : Function.Injective f) (hg : Function.Injective g) (hj : f 1 = g 0)
    (h0 : f 0 = mark p) (h1 : g 1 = mark q)
    (hfa : ∀ s, s ≠ 0 → f s ∉ marks)
    (hga : ∀ t, t ≠ 1 → g t ∉ marks)
    (hm : ∀ s t, f s = g t → (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1)) : ProperArc where
  first := p
  last := q
  param := (joinedPath f g hj).toContinuousMap
  start := (joinedPath f g hj).source.trans h0
  finish := (joinedPath f g hj).target.trans h1
  avoids s hs0 hs1 := by
    change joinedPath f g hj s ∉ marks
    simp only [joinedPath, Topo.PLBigonSurgery.arcPath, Path.trans_apply, Path.cast_coe]
    split_ifs with hs
    · apply hfa
      intro he
      have e := congrArg Subtype.val he
      dsimp at e
      apply hs0
      apply Subtype.ext
      simp only [Set.Icc.coe_zero]
      linarith
    · apply hga
      intro he
      have e := congrArg Subtype.val he
      dsimp at e
      apply hs1
      apply Subtype.ext
      simp only [Set.Icc.coe_one]
      linarith
  simple := joinedPath_simple hf hg hj hm

theorem concatProper_carrier (p q : Mark) (f g : C(unitInterval, Space))
    (hf : Function.Injective f) (hg : Function.Injective g) (hj : f 1 = g 0)
    (h0 : f 0 = mark p) (h1 : g 1 = mark q)
    (hfa : ∀ s, s ≠ 0 → f s ∉ marks)
    (hga : ∀ t, t ≠ 1 → g t ∉ marks)
    (hm : ∀ s t, f s = g t → (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1)) :
    (concatProper p q f g hf hg hj h0 h1 hfa hga hm).carrier =
      Set.range f ∪ Set.range g := by
  change Set.range (joinedPath f g hj) = _
  rw [joinedPath, Path.trans_range]
  rfl

end Topo.MarkedSphere.HatcherSurgery
