import Topo.ClassicalInputs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Convex

/-! Two disjoint embedded segments with the same endpoints form a Jordan
curve. Empty Jordan discs give proper homotopies, with all marks avoided. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere
open ClassicalInputs

def SegmentWitness.path {Z : Set Space} (a : SegmentWitness Z) :
    Path (mark a.first) (mark a.last) where
  toFun := a.param
  continuous_toFun := a.continuous
  source' := a.start
  target' := a.finish

def SegmentWitness.reverse {Z : Set Space} (a : SegmentWitness Z) :
    SegmentWitness Z where
  first := a.last
  last := a.first
  distinct := a.distinct.symm
  param := a.param ∘ unitInterval.symm
  continuous := a.continuous.comp unitInterval.continuous_symm
  injective := a.injective.comp unitInterval.symm_involutive.injective
  image := by rw [Set.range_comp, unitInterval.symm_involutive.surjective.range_eq,
    Set.image_univ, a.image]
  start := by simp [a.finish]
  finish := by simp [a.start]
  avoids s hs0 hs1 := a.avoids _
    (fun h ↦ hs1 (unitInterval.symm_eq_zero.mp h))
    (fun h ↦ hs0 (unitInterval.symm_eq_one.mp h))

/-- Choose orientation by the actual endpoint labels, without changing the
underlying arc or its ambient isotopy class. -/
theorem SegmentWitness.align {Z Z' : Set Space} (a : SegmentWitness Z)
    (b : SegmentWitness Z') (he : MarkedSphere.endpoints Z = MarkedSphere.endpoints Z') :
    ∃ b' : SegmentWitness Z', a.first = b'.first ∧ a.last = b'.last := by
  rw [a.endpoints, b.endpoints] at he
  have hf : a.first = b.first ∨ a.first = b.last := by
    have hm : a.first ∈ ({b.first, b.last} : Finset Mark) := he ▸ (by simp)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hl : a.last = b.first ∨ a.last = b.last := by
    have hm : a.last ∈ ({b.first, b.last} : Finset Mark) := he ▸ (by simp)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases hf with hf | hf
  · refine ⟨b, hf, ?_⟩
    exact hl.resolve_left (fun h ↦ a.distinct (hf.trans h.symm))
  · refine ⟨b.reverse, hf, ?_⟩
    exact hl.resolve_right (fun h ↦ a.distinct (hf.trans h.symm))

theorem SegmentWitness.intersection_parameters {Z Z' : Set Space}
    (a : SegmentWitness Z) (b : SegmentWitness Z')
    (hf : a.first = b.first) (hl : a.last = b.last)
    (hd : Disjoint (Z \ marks) (Z' \ marks))
    {s t : unitInterval} (hst : a.param s = b.param t) :
    (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
  by_cases hs0 : s = 0
  · left
    refine ⟨hs0, b.injective ?_⟩
    rw [← hst, hs0, a.start, b.start, hf]
  by_cases hs1 : s = 1
  · right
    refine ⟨hs1, b.injective ?_⟩
    rw [← hst, hs1, a.finish, b.finish, hl]
  have hm := a.avoids s hs0 hs1
  have has : a.param s ∈ Z := a.image.subset (Set.mem_range_self s)
  have hbt : b.param t ∈ Z' := b.image.subset (Set.mem_range_self t)
  exact False.elim (Set.disjoint_left.mp hd ⟨has, hm⟩ ⟨hst.symm ▸ hbt, hm⟩)

/-- Convert an endpoint-identified path to a continuous map on the actual
unit circle. Injectivity is only required on the half-open parameter interval. -/
def closedPathCircle {p : Space} (L : Path p p) : C(Circle, Space) :=
  ⟨AddCircle.liftIco (1 : ℝ) 0 L.extend ∘
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm,
    (AddCircle.liftIco_zero_continuous (by simp)
      L.extend.continuous.continuousOn).comp (Homeomorph.continuous _)⟩

theorem closedPathCircle_injective {p : Space} (L : Path p p)
    (hL : Set.InjOn L.extend (Set.Ico 0 1)) :
    Function.Injective (closedPathCircle L) := by
  intro z w h
  let e := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let x := AddCircle.equivIco (1 : ℝ) 0 (e.symm z)
  let y := AddCircle.equivIco (1 : ℝ) 0 (e.symm w)
  have hxy : (x : ℝ) = y := hL (by simpa using x.2) (by simpa using y.2) h
  have hsub : x = y := Subtype.ext hxy
  exact e.symm.injective ((AddCircle.equivIco (1 : ℝ) 0).injective hsub)

theorem closedPathCircle_range {p : Space} (L : Path p p) :
    Set.range (closedPathCircle L) = Set.range L := by
  apply Set.Subset.antisymm
  · rintro x ⟨z, rfl⟩
    let t := AddCircle.equivIco (1 : ℝ) 0
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z)
    change L.extend t ∈ Set.range L
    rw [L.extend_range.symm]
    exact Set.mem_range_self _
  · rintro x ⟨t, rfl⟩
    by_cases ht : t = 1
    · have he : L t = L 0 := by simp [ht]
      rw [he]
      refine ⟨AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero 0, ?_⟩
      change AddCircle.liftIco (1 : ℝ) 0 L.extend _ = _
      rw [Homeomorph.symm_apply_apply]
      have h := AddCircle.liftIco_zero_coe_apply (f := L.extend)
        (show (0 : ℝ) ∈ Set.Ico 0 1 by norm_num)
      simpa using h
    · refine ⟨AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
        (t.1 : AddCircle (1 : ℝ)), ?_⟩
      change AddCircle.liftIco (1 : ℝ) 0 L.extend _ = _
      rw [Homeomorph.symm_apply_apply,
        AddCircle.liftIco_zero_coe_apply ⟨t.2.1, lt_of_le_of_ne t.2.2
          (fun he ↦ ht (Subtype.ext he))⟩, L.extend_extends']

def SegmentWitness.joined {Z Z' : Set Space}
    (a : SegmentWitness Z) (b : SegmentWitness Z')
    (hf : a.first = b.first) (hl : a.last = b.last) :
    Path (mark a.first) (mark a.first) :=
  a.path.trans (b.path.cast (congrArg mark hf) (congrArg mark hl)).symm

theorem SegmentWitness.joined_injOn {Z Z' : Set Space}
    (a : SegmentWitness Z) (b : SegmentWitness Z')
    (hf : a.first = b.first) (hl : a.last = b.last)
    (hd : Disjoint (Z \ marks) (Z' \ marks)) :
    Set.InjOn (a.joined b hf hl).extend (Set.Ico 0 1) := by
  intro x hx y hy h
  rw [Path.extend_apply (a.joined b hf hl) ⟨hx.1, hx.2.le⟩,
    Path.extend_apply (a.joined b hf hl) ⟨hy.1, hy.2.le⟩] at h
  simp only [joined, Path.trans_apply, Path.symm_apply, Path.cast_coe] at h
  split_ifs at h with hxh hyh hyh
  · have he := congrArg Subtype.val (a.injective h)
    dsimp at he
    linarith
  · have he := a.intersection_parameters b hf hl hd h
    rcases he with ⟨he, ht⟩ | ⟨he, ht⟩
    all_goals
      have hs := congrArg Subtype.val he
      have ht' := congrArg Subtype.val ht
      dsimp [unitInterval.symm] at hs ht'
      linarith [hy.2]
  · have he := a.intersection_parameters b hf hl hd h.symm
    rcases he with ⟨he, ht⟩ | ⟨he, ht⟩
    all_goals
      have hs := congrArg Subtype.val he
      have ht' := congrArg Subtype.val ht
      dsimp [unitInterval.symm] at hs ht'
      linarith [hx.2]
  · have he := congrArg Subtype.val (b.injective h)
    dsimp [unitInterval.symm] at he
    linarith

/-- The actual union is Jordan; endpoints are not filled or removed by a
homotopy in this construction. -/
theorem SegmentWitness.union_circle {Z Z' : Set Space}
    (a : SegmentWitness Z) (b : SegmentWitness Z')
    (hf : a.first = b.first) (hl : a.last = b.last)
    (hd : Disjoint (Z \ marks) (Z' \ marks)) :
    ∃ f : C(Circle, Space), Function.Injective f ∧ Set.range f = Z ∪ Z' := by
  refine ⟨closedPathCircle (a.joined b hf hl),
    closedPathCircle_injective _ (a.joined_injOn b hf hl hd), ?_⟩
  rw [closedPathCircle_range, joined, Path.trans_range, Path.symm_range]
  change Set.range a.param ∪ Set.range b.param = _
  rw [a.image, b.image]

end Topo.MarkedSphere

namespace Topo.ClassicalInputs
open MarkedSphere

theorem JordanSides.legal_closedSide_interior {Z : Set Space} (J : JordanSides Z)
    (b : Bool) : interior (closure (J.side b)) = J.side b := by
  have hd : Disjoint (J.side b) (J.side (!b)) := by
    cases b
    · exact J.disjoint
    · exact J.disjoint.symm
  apply Set.Subset.antisymm
  · intro x hx
    have hxc := interior_subset hx
    rw [closure_eq_self_union_frontier, J.boundary] at hxc
    rcases hxc with hxc | hxc
    · exact hxc
    · have hother : x ∈ closure (J.side (!b)) := by
        rw [← J.boundary (!b)] at hxc
        exact hxc.1
      obtain ⟨y, hy, hyo⟩ := mem_closure_iff.mp hother _ isOpen_interior hx
      have hdis : closure (J.side b) ⊆ (J.side (!b))ᶜ :=
        closure_minimal hd.subset_compl_right (J.open_side (!b)).isClosed_compl
      exact False.elim (hdis (interior_subset hy) hyo)
  · exact interior_maximal subset_closure (J.open_side b)

theorem JordanSides.legal_closedSide_frontier {Z : Set Space} (J : JordanSides Z)
    (b : Bool) : frontier (closure (J.side b)) = Z := by
  rw [frontier, closure_closure, J.legal_closedSide_interior]
  simpa only [frontier, (J.open_side b).interior_eq] using J.boundary b

/-- Both intrinsic disk coordinates and the actual sphere boundary/interior
are retained; an open disk chart alone would not suffice. -/
def JordanSides.legal_diskPatch {Z : Set Space} (J : JordanSides Z) (b : Bool) :
    DiskPatch (closure (J.side b)) where
  closed := isClosed_closure
  chart := J.closedSide b
  inside := (J.inside b).trans (J.legal_closedSide_interior b).symm
  boundary := (J.circle b).trans (J.legal_closedSide_frontier b).symm

def discMix (t : unitInterval) (p q : ClosedDisc) : ClosedDisc :=
  ⟨(1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1,
    (convex_closedBall (0 : Plane) 1) p.2 q.2
      (sub_nonneg.mpr t.2.2) t.2.1 (by ring)⟩

@[simp] theorem discMix_zero (p q : ClosedDisc) : discMix 0 p q = p := by
  apply Subtype.ext
  simp [discMix]

@[simp] theorem discMix_one (p q : ClosedDisc) : discMix 1 p q = q := by
  apply Subtype.ext
  simp [discMix]

@[simp] theorem discMix_same (t : unitInterval) (p : ClosedDisc) : discMix t p p = p := by
  apply Subtype.ext
  simp only [discMix, ← add_smul]
  simp

theorem discMix_continuous :
    Continuous (fun p : unitInterval × (ClosedDisc × ClosedDisc) ↦
      discMix p.1 p.2.1 p.2.2) := by
  apply Continuous.subtype_mk
  fun_prop

theorem discMix_inside {t : unitInterval} {p q : ClosedDisc}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (hpq : p ≠ q) : discMix t p q ∈ discInside := by
  apply norm_combo_lt_of_ne
  · simpa only [Metric.mem_closedBall, dist_zero_right] using p.2
  · simpa only [Metric.mem_closedBall, dist_zero_right] using q.2
  · exact fun he ↦ hpq (Subtype.ext he)
  · have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2
      (fun he ↦ ht1 (Subtype.ext he))
    linarith
  · exact lt_of_le_of_ne t.2.1 (fun he ↦ ht0 (Subtype.ext he.symm))
  · ring

/-- Interpolation in the Schoenflies disk is proper: at intermediate times
distinct boundary arc points move into the unmarked open side. In particular
the homotopy never crosses either filled-in endpoint. -/
theorem JordanSides.empty_segment_homotopy {Z Z' : Set Space}
    (J : JordanSides (Z ∪ Z')) (c : Bool)
    (a : SegmentWitness Z) (b : SegmentWitness Z')
    (hf : a.first = b.first) (hl : a.last = b.last)
    (hd : Disjoint (Z \ marks) (Z' \ marks))
    (hempty : Disjoint (J.side c) marks) : ProperSegmentHomotopy a b Set.univ := by
  have haC (s : unitInterval) : a.param s ∈ closure (J.side c) := by
    apply frontier_subset_closure
    rw [J.boundary]
    left
    exact a.image.subset (Set.mem_range_self s)
  have hbC (s : unitInterval) : b.param s ∈ closure (J.side c) := by
    apply frontier_subset_closure
    rw [J.boundary]
    right
    exact b.image.subset (Set.mem_range_self s)
  let A : unitInterval → ClosedDisc := fun s ↦ (J.closedSide c).symm ⟨a.param s, haC s⟩
  let B : unitInterval → ClosedDisc := fun s ↦ (J.closedSide c).symm ⟨b.param s, hbC s⟩
  have hA : Continuous A := (J.closedSide c).symm.continuous.comp
    (a.continuous.subtype_mk haC)
  have hB : Continuous B := (J.closedSide c).symm.continuous.comp
    (b.continuous.subtype_mk hbC)
  let h : C(unitInterval × unitInterval, Space) :=
    ⟨fun st ↦ (J.closedSide c (discMix st.2 (A st.1) (B st.1))).1,
      continuous_subtype_val.comp ((J.closedSide c).continuous.comp
        (discMix_continuous.comp
          (continuous_snd.prodMk ((hA.comp continuous_fst).prodMk
            (hB.comp continuous_fst)))))⟩
  have hzero (s : unitInterval) : h (s, 0) = a.param s := by
    simp [h, A]
  have hone (s : unitInterval) : h (s, 1) = b.param s := by
    simp [h, B]
  have start : A 0 = B 0 := by
    apply congrArg (J.closedSide c).symm
    apply Subtype.ext
    exact a.start.trans ((congrArg mark hf).trans b.start.symm)
  have finish : A 1 = B 1 := by
    apply congrArg (J.closedSide c).symm
    apply Subtype.ext
    exact a.finish.trans ((congrArg mark hl).trans b.finish.symm)
  refine ⟨h, hzero, hone, ?_, ?_, fun _ _ ↦ Set.mem_univ _, ?_⟩
  · intro t
    change (J.closedSide c (discMix t (A 0) (B 0))).1 = _
    rw [← start, discMix_same]
    simp [A]
  · intro t
    change (J.closedSide c (discMix t (A 1) (B 1))).1 = _
    rw [← finish, discMix_same]
    simp [A]
  · intro s t hs0 hs1
    by_cases ht0 : t = 0
    · subst t
      rw [hzero]
      exact a.avoids s hs0 hs1
    by_cases ht1 : t = 1
    · subst t
      rw [hone]
      exact b.avoids s hs0 hs1
    have hab : A s ≠ B s := by
      intro he
      have he' : a.param s = b.param s := by
        have he' := congrArg (fun p ↦ (J.closedSide c p).1) he
        simpa only [A, B, Homeomorph.apply_symm_apply] using he'
      rcases a.intersection_parameters b hf hl hd he' with ⟨h, _⟩ | ⟨h, _⟩
      · exact hs0 h
      · exact hs1 h
    have hi : h (s, t) ∈ J.side c := by
      rw [← J.inside c]
      exact ⟨_, ⟨_, discMix_inside ht0 ht1 hab, rfl⟩, rfl⟩
    exact fun hm ↦ Set.disjoint_left.mp hempty hi hm

end Topo.ClassicalInputs
