import Topo.BranchedArcLiftResults
import Mathlib.Topology.Order.ProjIcc

/-! An explicit circle for any connected unbranched double-circle lift.
The three-meridian relation is not assumed in this general theorem. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoPreimages
open GenusTwoCoverInputs

private instance twoPositive : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

def clampTime : ℝ → unitInterval := Set.projIcc 0 1 (by norm_num)

private theorem clampTime_mem {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    clampTime t = ⟨t, ht⟩ := Set.projIcc_of_mem _ ht

@[simp] private theorem clampTime_zero : clampTime 0 = 0 := by
  apply Subtype.ext
  norm_num [clampTime, Set.projIcc]

@[simp] private theorem clampTime_one : clampTime 1 = 1 := by
  apply Subtype.ext
  norm_num [clampTime, Set.projIcc]

def twiceLift (C : Cover) (f : C(unitInterval, GenusTwo.Space)) (t : ℝ) : GenusTwo.Space :=
  if t ≤ 1 then f (clampTime t) else C.deck (f (clampTime (t - 1)))

theorem twiceLift_continuous (C : Cover) (f : C(unitInterval, GenusTwo.Space))
    (hs : f 1 = C.deck (f 0)) : Continuous (twiceLift C f) := by
  apply continuous_if_le continuous_id continuous_const
    (f.continuous.comp continuous_projIcc).continuousOn
    (C.deck.continuous.comp (f.continuous.comp
      (continuous_projIcc.comp (continuous_id.sub continuous_const)))).continuousOn
  intro t ht
  have ht1 : t = 1 := ht
  subst t
  change f (clampTime 1) = C.deck (f (clampTime (1 - 1)))
  simpa using hs

private theorem twiceLift_first (C : Cover) (f : C(unitInterval, GenusTwo.Space))
    {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    twiceLift C f t = f ⟨t, ht.1, ht.2.le⟩ := by
  rw [twiceLift, ite_eq_left ht.2.le, clampTime_mem ⟨ht.1, ht.2.le⟩]

private theorem twiceLift_second (C : Cover) (f : C(unitInterval, GenusTwo.Space))
    (hs : f 1 = C.deck (f 0)) {t : ℝ} (ht : t ∈ Set.Ico (1 : ℝ) 2) :
    twiceLift C f t = C.deck (f ⟨t - 1, by constructor <;> linarith [ht.1, ht.2]⟩) := by
  by_cases hle : t ≤ 1
  · have he : t = 1 := le_antisymm hle ht.1
    subst t
    have h0 : (⟨(1 : ℝ) - 1, by constructor <;> norm_num⟩ : unitInterval) = 0 :=
      Subtype.ext (by norm_num)
    simpa only [twiceLift, le_refl, ite_true, clampTime_one, h0] using hs
  · rw [twiceLift, ite_eq_right hle, clampTime_mem (by constructor <;> linarith [ht.1, ht.2])]

private theorem twiceLift_ends (C : Cover) (f : C(unitInterval, GenusTwo.Space))
    (hs : f 1 = C.deck (f 0)) : twiceLift C f 0 = twiceLift C f 2 := by
  rw [twiceLift_first C f (show (0 : ℝ) ∈ Set.Ico 0 1 by norm_num)]
  have h2 : ¬ (2 : ℝ) ≤ 1 := by norm_num
  rw [twiceLift, ite_eq_right h2]
  have hc : clampTime ((2 : ℝ) - 1) = 1 := by
    convert clampTime_mem (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num) using 1 <;> norm_num
  rw [hc, hs, C.deck_square]
  congr 1

def twiceCircleParam (C : Cover) (f : C(unitInterval, GenusTwo.Space)) :
    AddCircle (2 : ℝ) → GenusTwo.Space := AddCircle.liftIco 2 0 (twiceLift C f)

theorem twiceCircleParam_continuous (C : Cover) (f : C(unitInterval, GenusTwo.Space))
    (hs : f 1 = C.deck (f 0)) : Continuous (twiceCircleParam C f) :=
  AddCircle.liftIco_zero_continuous (twiceLift_ends C f hs)
    (twiceLift_continuous C f hs).continuousOn

private def reduceTime (t : ℝ) : ℝ := if t < 1 then t else t - 1

private theorem reduceTime_mem {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 2) :
    reduceTime t ∈ Set.Ico (0 : ℝ) 1 := by
  unfold reduceTime
  split_ifs with h
  · exact ⟨ht.1, h⟩
  · constructor <;> linarith [ht.2, le_of_not_gt h]

private theorem reduceTime_coe (t : ℝ) :
    ((reduceTime t : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
  unfold reduceTime
  split_ifs
  · rfl
  · rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]

private theorem twiceLift_reduced (C : Cover) (f : C(unitInterval, GenusTwo.Space))
    (hs : f 1 = C.deck (f 0)) {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 2) :
    twiceLift C f t =
      if t < 1 then f ⟨reduceTime t, (reduceTime_mem ht).1, (reduceTime_mem ht).2.le⟩
      else C.deck (f ⟨reduceTime t, (reduceTime_mem ht).1, (reduceTime_mem ht).2.le⟩) := by
  by_cases h : t < 1
  · simpa only [h, ite_true, ite_false, reduceTime] using twiceLift_first C f ⟨ht.1, h⟩
  · simpa only [h, ite_true, ite_false, reduceTime] using
      twiceLift_second C f hs ⟨le_of_not_gt h, ht.2⟩

private theorem twiceLift_injOn (C : Cover) (a : C(Circle, Sphere))
    (hai : Function.Injective a) (ha : ∀ z, a z ∉ MarkedSphere.marks)
    (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a (closeInterval t)) (hs : f 1 = C.deck (f 0)) :
    Set.InjOn (twiceLift C f) (Set.Ico (0 : ℝ) 2) := by
  intro x hx y hy hxy
  let tx : unitInterval := ⟨reduceTime x, (reduceTime_mem hx).1, (reduceTime_mem hx).2.le⟩
  let ty : unitInterval := ⟨reduceTime y, (reduceTime_mem hy).1, (reduceTime_mem hy).2.le⟩
  have hpx : C.p (twiceLift C f x) = a (closeInterval tx) := by
    rw [twiceLift_reduced C f hs hx]
    split_ifs <;> simp only [deck_over, hp, tx]
  have hpy : C.p (twiceLift C f y) = a (closeInterval ty) := by
    rw [twiceLift_reduced C f hs hy]
    split_ifs <;> simp only [deck_over, hp, ty]
  have htc : closeInterval tx = closeInterval ty :=
    hai (hpx.symm.trans ((congrArg C.p hxy).trans hpy))
  have htr : reduceTime x = reduceTime y := by
    have hc : ((reduceTime x : ℝ) : AddCircle (1 : ℝ)) =
        ((reduceTime y : ℝ) : AddCircle (1 : ℝ)) := unitCircleHomeo.injective htc
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (a := (0 : ℝ)) (by simpa using reduceTime_mem hx)
      (by simpa using reduceTime_mem hy)).mp hc
  have htt : tx = ty := Subtype.ext htr
  have hn : C.deck (f tx) ≠ f tx := fun he ↦
    ha (closeInterval tx) (by rw [← hp]; exact (C.fixed_iff _).mp he)
  rw [twiceLift_reduced C f hs hx, twiceLift_reduced C f hs hy] at hxy
  change (if x < 1 then f tx else C.deck (f tx)) =
    (if y < 1 then f ty else C.deck (f ty)) at hxy
  rw [← htt] at hxy
  by_cases hxl : x < 1 <;> by_cases hyl : y < 1
  · simpa only [reduceTime, hxl, hyl, ite_true, ite_false] using htr
  · exact False.elim (hn (by simpa only [hxl, hyl, ite_true, ite_false] using hxy.symm))
  · exact False.elim (hn (by simpa only [hxl, hyl, ite_true, ite_false] using hxy))
  · have he : x - 1 = y - 1 := by
      simpa only [reduceTime, hxl, hyl, ite_true, ite_false] using htr
    linarith

theorem twiceCircleParam_injective (C : Cover) (a : C(Circle, Sphere))
    (hai : Function.Injective a) (ha : ∀ z, a z ∉ MarkedSphere.marks)
    (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a (closeInterval t)) (hs : f 1 = C.deck (f 0)) :
    Function.Injective (twiceCircleParam C f) := by
  intro x y he
  obtain ⟨s, hsI, rfl⟩ := AddCircle.eq_coe_Ico x
  obtain ⟨t, htI, rfl⟩ := AddCircle.eq_coe_Ico y
  have hst : s = t := twiceLift_injOn C a hai ha f hp hs hsI htI (by
    simpa only [twiceCircleParam, AddCircle.liftIco_zero_coe_apply hsI,
      AddCircle.liftIco_zero_coe_apply htI] using he)
  exact congrArg (fun q : ℝ ↦ (q : AddCircle (2 : ℝ))) hst

theorem twiceCircleParam_range (C : Cover) (a : C(Circle, Sphere))
    (f : C(unitInterval, GenusTwo.Space))
    (hp : ∀ t, C.p (f t) = a (closeInterval t)) (hs : f 1 = C.deck (f 0)) :
    Set.range (twiceCircleParam C f) = C.p ⁻¹' Set.range a := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, ht, rfl⟩ := AddCircle.eq_coe_Ico z
    rw [twiceCircleParam, AddCircle.liftIco_zero_coe_apply ht,
      twiceLift_reduced C f hs ht]
    split_ifs
    · exact ⟨_, (hp _).symm⟩
    · exact ⟨_, ((deck_over C _).trans (hp _)).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨t, ht, htz⟩ := AddCircle.eq_coe_Ico (unitCircleHomeo.symm z)
    let u : unitInterval := ⟨t, ht.1, ht.2.le⟩
    have hu : closeInterval u = z := by
      change unitCircleHomeo (t : AddCircle (1 : ℝ)) = z
      rw [htz, Homeomorph.apply_symm_apply]
    have hf : twiceCircleParam C f (t : AddCircle (2 : ℝ)) = f u := by
      rw [twiceCircleParam, AddCircle.liftIco_zero_coe_apply (by
        constructor; exact ht.1; linarith [ht.2]), twiceLift_first C f ht]
    have hd : twiceCircleParam C f ((t + 1 : ℝ) : AddCircle (2 : ℝ)) = C.deck (f u) := by
      rw [twiceCircleParam, AddCircle.liftIco_zero_coe_apply (by
        constructor <;> linarith [ht.1, ht.2]),
        twiceLift_second C f hs (by constructor <;> linarith [ht.1, ht.2])]
      congr 2
      apply Subtype.ext
      dsimp [u]
      ring
    rcases (C.fibers (f u) x).mp ((hp u).trans (hu ▸ hz)) with he | he
    · exact ⟨(t : AddCircle (2 : ℝ)), hf.trans he.symm⟩
    · exact ⟨((t + 1 : ℝ) : AddCircle (2 : ℝ)), hd.trans he.symm⟩

/-- A connected unbranched full preimage is genuinely an embedded circle. -/
theorem connected_preimage_circle (C : Cover) (hL : UnbranchedHomotopyLifting)
    {Z : Set Sphere} (a : SurfaceCurves.CircleWitness Z)
    (ha : Disjoint Z MarkedSphere.marks) (hc : IsConnected (C.p ⁻¹' Z)) :
    Nonempty (SurfaceCurves.CircleWitness (C.p ⁻¹' Z)) := by
  let ac : C(Circle, Sphere) := ⟨a.param, a.embedding.continuous⟩
  have han : ∀ z, ac z ∉ MarkedSphere.marks := fun z hm ↦
    Set.disjoint_left.mp ha (a.image.le ⟨z, rfl⟩) hm
  obtain ⟨f, hp⟩ := circle_interval_lift C hL ac han
  have hs : f 1 = C.deck (f 0) :=
    (circle_preimage_connected_iff_sheet_swap C ac a.embedding.injective han f hp).mp
      (by simpa only [ac, ContinuousMap.coe_mk, a.image] using hc)
  let e : Circle ≃ₜ AddCircle (2 : ℝ) := (AddCircle.homeomorphCircle (by norm_num)).symm
  have : T2Space GenusTwo.Space := C.regular.1
  refine ⟨⟨twiceCircleParam C f ∘ e,
    ((twiceCircleParam_continuous C f hs).comp e.continuous).isClosedEmbedding
      ((twiceCircleParam_injective C ac a.embedding.injective han f hp hs).comp e.injective)
        |>.isEmbedding, ?_⟩⟩
  rw [Set.range_comp, Set.range_eq_univ.mpr e.surjective, Set.image_univ,
    twiceCircleParam_range C ac f hp hs]
  change C.p ⁻¹' Set.range a.param = C.p ⁻¹' Z
  rw [a.image]

end Topo.GenusTwoPreimages
