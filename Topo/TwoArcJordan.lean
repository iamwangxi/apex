import Topo.RibbonFrontier
import Mathlib.Topology.Piecewise

/-! Two disjoint embedded intervals with the same endpoints form an embedded
circle. This is an explicit semicircle gluing construction, not an input. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon
open MarkedSphere ClassicalInputs

def SegmentWitness.reverse {Z : Set Space} (w : SegmentWitness Z) : SegmentWitness Z where
  first := w.last
  last := w.first
  distinct := w.distinct.symm
  param t := w.param (unitInterval.symm t)
  continuous := w.continuous.comp unitInterval.continuous_symm
  injective := w.injective.comp unitInterval.symmHomeomorph.injective
  image := by
    change Set.range (w.param ∘ unitInterval.symm) = Z
    have hs : Function.Surjective unitInterval.symm := unitInterval.symmHomeomorph.surjective
    rw [Set.range_comp, hs.range_eq, Set.image_univ, w.image]
  start := by simpa using w.finish
  finish := by simpa using w.start
  avoids t h0 h1 := w.avoids _ (by simpa using h1) (by simpa using h0)

theorem segment_orient {Z W : Set Space} (a : SegmentWitness Z)
    (b : SegmentWitness W) (he : endpoints Z = endpoints W) :
    ∃ b' : SegmentWitness W, b'.first = a.first ∧ b'.last = a.last := by
  have hp : {a.first, a.last} = ({b.first, b.last} : Finset Mark) :=
    a.endpoints.symm.trans (he.trans b.endpoints)
  have hb : b.first = a.first ∨ b.first = a.last := by
    have h : b.first ∈ ({a.first, a.last} : Finset Mark) := hp.symm ▸ (by simp)
    simpa using h
  have hbl : b.last = a.first ∨ b.last = a.last := by
    have h : b.last ∈ ({a.first, a.last} : Finset Mark) := hp.symm ▸ (by simp)
    simpa using h
  rcases hb with hb | hb
  · refine ⟨b, hb, ?_⟩
    rcases hbl with hbl | hbl
    · exact False.elim (b.distinct (hb.trans hbl.symm))
    · exact hbl
  · refine ⟨SegmentWitness.reverse b, ?_, hb⟩
    rcases hbl with hbl | hbl
    · exact hbl
    · exact False.elim (b.distinct (hb.trans hbl.symm))

theorem circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  simpa only [Complex.normSq_apply, pow_two] using Circle.normSq_coe z

def circleTime (z : Circle) : unitInterval := ⟨(1 - (z : ℂ).re) / 2, by
  have h := Complex.abs_re_le_norm (z : ℂ)
  rw [Circle.norm_coe] at h
  have h' := (abs_le.mp h)
  constructor <;> linarith⟩

theorem circleTime_continuous : Continuous circleTime := by
  apply Continuous.subtype_mk
  fun_prop

theorem circleTime_ext {z w : Circle} (ht : circleTime z = circleTime w)
    (hs : (0 ≤ (z : ℂ).im ∧ 0 ≤ (w : ℂ).im) ∨
      ((z : ℂ).im < 0 ∧ (w : ℂ).im < 0)) : z = w := by
  have hr : (z : ℂ).re = (w : ℂ).re := by
    have ht' := congrArg Subtype.val ht
    change (1 - (z : ℂ).re) / 2 = (1 - (w : ℂ).re) / 2 at ht'
    linarith
  apply Circle.ext
  apply Complex.ext hr
  have hz := circle_sq z
  have hw := circle_sq w
  rw [hr] at hz
  rcases hs with ⟨hz0, hw0⟩ | ⟨hz0, hw0⟩ <;> nlinarith [sq_nonneg ((z : ℂ).im - (w : ℂ).im)]

theorem circleTime_endpoint_of_im_zero {z : Circle} (hz : (z : ℂ).im = 0) :
    circleTime z = 0 ∨ circleTime z = 1 := by
  have h := circle_sq z
  have hr : (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
    rw [hz] at h
    have hp : ((z : ℂ).re - 1) * ((z : ℂ).re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with hp | hp
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hr with hr | hr
  · left; apply Subtype.ext; simp [circleTime, hr]
  · right; apply Subtype.ext; simp [circleTime, hr]

theorem circleTime_interior_of_im_neg {z : Circle} (hz : (z : ℂ).im < 0) :
    circleTime z ≠ 0 ∧ circleTime z ≠ 1 := by
  have hs := circle_sq z
  constructor <;> intro h <;> have ht := congrArg Subtype.val h
  · change (1 - (z : ℂ).re) / 2 = 0 at ht
    have hr : (z : ℂ).re = 1 := by linarith
    rw [hr] at hs
    nlinarith
  · change (1 - (z : ℂ).re) / 2 = 1 at ht
    have hr : (z : ℂ).re = -1 := by linarith
    rw [hr] at hs
    nlinarith

def semicirclePoint (t : unitInterval) (b : Bool) : Circle := by
  let r := 1 - 2 * (t : ℝ)
  let s := Real.sqrt (1 - r ^ 2)
  have hr : -1 ≤ r ∧ r ≤ 1 := by dsimp [r]; constructor <;> linarith [t.2.1, t.2.2]
  have hnon : 0 ≤ 1 - r ^ 2 := by nlinarith
  have hs : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt hnon
  let z : ℂ := ⟨r, if b then -s else s⟩
  refine ⟨z, mem_sphere_zero_iff_norm.mpr ?_⟩
  have hn : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    change r * r + (if b then -s else s) * (if b then -s else s) = 1
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith
  nlinarith [norm_nonneg z]

@[simp] theorem circleTime_semicirclePoint (t : unitInterval) (b : Bool) :
    circleTime (semicirclePoint t b) = t := by
  apply Subtype.ext
  change (1 - (1 - 2 * (t : ℝ))) / 2 = (t : ℝ)
  ring

theorem semicirclePoint_upper (t : unitInterval) :
    0 ≤ ((semicirclePoint t false : Circle) : ℂ).im := Real.sqrt_nonneg _

theorem semicirclePoint_lower (t : unitInterval) :
    (((semicirclePoint t true : Circle) : ℂ).im < 0) ∨ t = 0 ∨ t = 1 := by
  by_cases h : t = 0 ∨ t = 1
  · exact Or.inr h
  · have ht : 0 < (t : ℝ) ∧ (t : ℝ) < 1 := by
      constructor
      · exact lt_of_le_of_ne t.2.1 (fun he ↦ h (Or.inl (Subtype.ext he.symm)))
      · exact lt_of_le_of_ne t.2.2 (fun he ↦ h (Or.inr (Subtype.ext he)))
    left
    change -Real.sqrt (1 - (1 - 2 * (t : ℝ)) ^ 2) < 0
    have hp : 0 < 1 - (1 - 2 * (t : ℝ)) ^ 2 := by nlinarith
    exact neg_neg_of_pos (Real.sqrt_pos.2 hp)

theorem segment_param_mem {Z : Set Space} (a : SegmentWitness Z) (t : unitInterval) :
    a.param t ∈ Z := by
  have h : a.param t ∈ Set.range a.param := ⟨t, rfl⟩
  simpa only [a.image] using h

def gluedCircle {Z W : Set Space} (a : SegmentWitness Z) (b : SegmentWitness W) :
    Circle → Space := fun z ↦
  if 0 ≤ (z : ℂ).im then a.param (circleTime z) else b.param (circleTime z)

theorem gluedCircle_continuous {Z W : Set Space} (a : SegmentWitness Z)
    (b : SegmentWitness W) (hfirst : b.first = a.first) (hlast : b.last = a.last) :
    Continuous (gluedCircle a b) := by
  apply Continuous.if _ (a.continuous.comp circleTime_continuous)
    (b.continuous.comp circleTime_continuous)
  intro z hz
  have him : (z : ℂ).im = 0 := by
    have hcont : Continuous (fun z : Circle ↦ (z : ℂ).im) := by fun_prop
    have h := hcont.frontier_preimage_subset (Set.Ici (0 : ℝ)) hz
    simpa only [frontier_Ici, Set.mem_preimage, Set.mem_singleton_iff] using h
  rcases circleTime_endpoint_of_im_zero him with h | h
  · change a.param (circleTime z) = b.param (circleTime z)
    rw [h, a.start, b.start, hfirst]
  · change a.param (circleTime z) = b.param (circleTime z)
    rw [h, a.finish, b.finish, hlast]

theorem gluedCircle_injective {Z W : Set Space} (a : SegmentWitness Z)
    (b : SegmentWitness W) (hd : Disjoint (Z \ marks) (W \ marks)) :
    Function.Injective (gluedCircle a b) := by
  intro z w he
  by_cases hz : 0 ≤ (z : ℂ).im <;> by_cases hw : 0 ≤ (w : ℂ).im
  · simp only [gluedCircle, hz, hw, ↓reduceIte] at he
    exact circleTime_ext (a.injective he) (Or.inl ⟨hz, hw⟩)
  · simp only [gluedCircle, hz, hw, ↓reduceIte] at he
    have ht := circleTime_interior_of_im_neg (lt_of_not_ge hw)
    have hbm := b.avoids _ ht.1 ht.2
    exact False.elim (Set.disjoint_left.mp hd
      ⟨segment_param_mem a _, he.symm ▸ hbm⟩
      ⟨he.symm ▸ segment_param_mem b _, he.symm ▸ hbm⟩)
  · simp only [gluedCircle, hz, hw, ↓reduceIte] at he
    have ht := circleTime_interior_of_im_neg (lt_of_not_ge hz)
    have hbm := b.avoids _ ht.1 ht.2
    exact False.elim (Set.disjoint_left.mp hd
      ⟨he.symm ▸ segment_param_mem a _, hbm⟩
      ⟨segment_param_mem b _, hbm⟩)
  · simp only [gluedCircle, hz, hw, ↓reduceIte] at he
    exact circleTime_ext (b.injective he) (Or.inr ⟨lt_of_not_ge hz, lt_of_not_ge hw⟩)

theorem gluedCircle_range {Z W : Set Space} (a : SegmentWitness Z)
    (b : SegmentWitness W) (hfirst : b.first = a.first) (hlast : b.last = a.last) :
    Set.range (gluedCircle a b) = Z ∪ W := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    unfold gluedCircle
    split_ifs
    · exact Or.inl (segment_param_mem a _)
    · exact Or.inr (segment_param_mem b _)
  · rintro x (hx | hx)
    · rw [← a.image] at hx
      obtain ⟨t, rfl⟩ := hx
      refine ⟨semicirclePoint t false, ?_⟩
      simp [gluedCircle, semicirclePoint_upper]
    · rw [← b.image] at hx
      obtain ⟨t, rfl⟩ := hx
      rcases semicirclePoint_lower t with ht | rfl | rfl
      · refine ⟨semicirclePoint t true, ?_⟩
        simp [gluedCircle, not_le.mpr ht]
      · refine ⟨semicirclePoint 0 false, ?_⟩
        simp [gluedCircle, semicirclePoint_upper, a.start, b.start, hfirst]
      · refine ⟨semicirclePoint 1 false, ?_⟩
        simp [gluedCircle, semicirclePoint_upper, a.finish, b.finish, hlast]

theorem two_arcs_jordan {E : Type} [Fintype E] (G : ArcSystem E) {e f : E}
    (hne : e ≠ f) (hl : ¬ (G.arc e).Loop) (he : (G.arc e).ends = (G.arc f).ends) :
    ∃ c : C(Circle, Space), Function.Injective c ∧
      Set.range c = (G.arc e).1 ∪ (G.arc f).1 := by
  obtain ⟨a⟩ := (G.arc e).nonloop_iff_segment.mp hl
  have hlf : ¬ (G.arc f).Loop := by
    change (G.arc f).ends.card ≠ 1
    rw [← he]
    exact hl
  obtain ⟨b⟩ := (G.arc f).nonloop_iff_segment.mp hlf
  obtain ⟨b', hfirst, hlast⟩ := segment_orient a b he
  exact ⟨⟨gluedCircle a b', gluedCircle_continuous a b' hfirst hlast⟩,
    gluedCircle_injective a b' (G.disjoint e f hne), gluedCircle_range a b' hfirst hlast⟩

end Topo.RealRibbon
