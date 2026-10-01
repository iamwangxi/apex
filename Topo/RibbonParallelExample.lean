import Topo.RibbonExamples
import Topo.RibbonFaceCount

/-! Two explicit disjoint parallel pairs on the actual octahedrally marked
sphere. Their graph is the union of the sections x₀+x₁=±1. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon.Examples
open MarkedSphere ClassicalInputs

def bow (t : unitInterval) : ℝ := Real.sqrt (2 * (t : ℝ) * (1 - (t : ℝ)))

theorem bow_sq (t : unitInterval) : bow t ^ 2 = 2 * (t : ℝ) * (1 - (t : ℝ)) := by
  apply Real.sq_sqrt
  exact mul_nonneg (mul_nonneg (by norm_num) t.2.1) (sub_nonneg.mpr t.2.2)

theorem bow_pos {t : unitInterval} (h0 : t ≠ 0) (h1 : t ≠ 1) : 0 < bow t := by
  apply Real.sqrt_pos.mpr
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1
    (Ne.symm (fun h ↦ h0 (Subtype.ext h)))
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ h1 (Subtype.ext h))
  positivity

def pairVector (g b : Bool) (t : unitInterval) : Three :=
  (if g then -1 else 1) •
    ((1 - (t : ℝ)) • PiLp.single 2 0 1 + (t : ℝ) • PiLp.single 2 1 1 +
      (if b then -bow t else bow t) • PiLp.single 2 2 1)

theorem pairVector_norm (g b : Bool) (t : unitInterval) : ‖pairVector g b t‖ = 1 := by
  have hb := bow_sq t
  have hn : ‖pairVector g b t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    cases g <;> cases b <;>
      simp [pairVector, Fin.sum_univ_succ, PiLp.single_apply] <;> nlinarith
  nlinarith [norm_nonneg (pairVector g b t)]

def pairParam (g b : Bool) (t : unitInterval) : Space :=
  ⟨pairVector g b t, by simp [pairVector_norm]⟩

theorem pairParam_continuous (g b : Bool) : Continuous (pairParam g b) := by
  apply Continuous.subtype_mk
  unfold pairVector bow
  cases g <;> cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

theorem pairParam_injective (g b : Bool) : Function.Injective (pairParam g b) := by
  intro t s h
  have hy := congrArg (fun x : Space ↦ x.1 1) h
  apply Subtype.ext
  cases g <;> cases b <;> simp [pairParam, pairVector, PiLp.single_apply] at hy <;> linarith

def pairFirst (g : Bool) : Mark := if g then 3 else 0
def pairLast (g : Bool) : Mark := if g then 4 else 1

theorem pair_start (g b : Bool) : pairParam g b 0 = mark (pairFirst g) := by
  apply Subtype.ext
  ext i
  cases g <;> cases b <;> fin_cases i <;>
    norm_num [pairParam, pairVector, pairFirst, bow, mark, markVector, PiLp.single_apply]

theorem pair_finish (g b : Bool) : pairParam g b 1 = mark (pairLast g) := by
  apply Subtype.ext
  ext i
  cases g <;> cases b <;> fin_cases i <;>
    norm_num [pairParam, pairVector, pairLast, bow, mark, markVector, PiLp.single_apply]

theorem pair_avoids (g b : Bool) (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    pairParam g b t ∉ marks := by
  have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1
    (Ne.symm (fun h ↦ h0 (Subtype.ext h)))
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ h1 (Subtype.ext h))
  rintro ⟨v, hv⟩
  have hx := congrArg (fun x : Space ↦ x.1 0) hv
  have hy := congrArg (fun x : Space ↦ x.1 1) hv
  cases g <;> cases b <;> fin_cases v <;>
    norm_num [pairParam, pairVector, mark, markVector, PiLp.single_apply] at hx hy <;> linarith

def pairWitness (g b : Bool) : SegmentWitness (Set.range (pairParam g b)) where
  first := pairFirst g
  last := pairLast g
  distinct := by cases g <;> decide
  param := pairParam g b
  continuous := pairParam_continuous g b
  injective := pairParam_injective g b
  image := rfl
  start := pair_start g b
  finish := pair_finish g b
  avoids := pair_avoids g b

def pairArc (g b : Bool) : Arc := ⟨Set.range (pairParam g b), Or.inl ⟨pairWitness g b⟩⟩

@[simp] theorem pair_ends (g b : Bool) :
    (pairArc g b).ends = {pairFirst g, pairLast g} := (pairWitness g b).endpoints

def beltHeight (x : Space) : ℝ := x.1 0 + x.1 1

theorem beltHeight_continuous : Continuous beltHeight := by unfold beltHeight; fun_prop

@[simp] theorem pair_height (g b : Bool) (t : unitInterval) :
    beltHeight (pairParam g b t) = if g then -1 else 1 := by
  cases g <;> cases b <;> simp [beltHeight, pairParam, pairVector, PiLp.single_apply] <;> ring

theorem pair_interior_parameter {g b : Bool} {x : Space}
    (hx : x ∈ (pairArc g b).interior) :
    ∃ t : unitInterval, t ≠ 0 ∧ t ≠ 1 ∧ pairParam g b t = x := by
  obtain ⟨t, rfl⟩ := hx.1
  refine ⟨t, ?_, ?_, rfl⟩
  · intro h
    subst t
    exact hx.2 ⟨pairFirst g, (pair_start g b).symm⟩
  · intro h
    subst t
    exact hx.2 ⟨pairLast g, (pair_finish g b).symm⟩

theorem pair_interiors_disjoint {g b h c : Bool} (hn : (g, b) ≠ (h, c)) :
    Disjoint (pairArc g b).interior (pairArc h c).interior := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨t, ht0, ht1, htx⟩ := pair_interior_parameter hx
  obtain ⟨s, hs0, hs1, hsx⟩ := pair_interior_parameter hy
  have he : pairParam g b t = pairParam h c s := htx.trans hsx.symm
  have hh := congrArg beltHeight he
  rw [pair_height, pair_height] at hh
  have hz := congrArg (fun x : Space ↦ x.1 2) he
  have ht := bow_pos ht0 ht1
  have hs := bow_pos hs0 hs1
  cases g <;> cases h <;> cases b <;> cases c <;>
    first
    | exact hn rfl
    | solve | norm_num at hh
    | solve | norm_num [pairParam, pairVector, PiLp.single_apply] at hz; linarith

def parallelSystem : ArcSystem (Bool × Bool) where
  arc d := pairArc d.1 d.2
  vertices := {0, 1, 3, 4}
  endpoints_mem d v hv := by
    cases d with | mk g b => cases g <;> simp [pairFirst, pairLast] at hv ⊢ <;> tauto
  disjoint _ _ h := pair_interiors_disjoint h

theorem parallel_no_loops (d : Bool × Bool) : ¬ (parallelSystem.arc d).Loop :=
  (parallelSystem.arc d).nonloop_iff_segment.mpr ⟨pairWitness d.1 d.2⟩

theorem parallel_used : usedMarks parallelSystem Finset.univ = {0, 1, 3, 4} := by
  ext v
  fin_cases v <;> simp [usedMarks, parallelSystem, pairFirst, pairLast]

theorem upper_pair_locus (x : Space) :
    (∃ b : Bool, x ∈ (pairArc false b).1) ↔ beltHeight x = 1 := by
  constructor
  · rintro ⟨b, t, rfl⟩
    exact pair_height false b t
  · intro hx
    have hn : (x.1 0)^2 + (x.1 1)^2 + (x.1 2)^2 = 1 := by
      have hnorm : ‖x.1‖ = 1 := by simpa using x.2
      simpa [Fin.sum_univ_succ, hnorm, add_assoc] using
        (EuclideanSpace.real_norm_sq_eq x.1).symm
    change x.1 0 + x.1 1 = 1 at hx
    have ht : 0 ≤ x.1 1 ∧ x.1 1 ≤ 1 := by constructor <;> nlinarith [sq_nonneg (x.1 2)]
    let t : unitInterval := ⟨x.1 1, ht⟩
    have hb : bow t ^ 2 = (x.1 2)^2 := by
      have h := bow_sq t
      dsimp [t] at h
      nlinarith
    have hb0 : 0 ≤ bow t := Real.sqrt_nonneg _
    by_cases hz : 0 ≤ x.1 2
    · have he : bow t = x.1 2 := by nlinarith
      refine ⟨false, t, ?_⟩
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [pairParam, pairVector, t, PiLp.single_apply, he] <;> linarith
    · have he : bow t = -x.1 2 := by nlinarith
      refine ⟨true, t, ?_⟩
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [pairParam, pairVector, t, PiLp.single_apply, he] <;> linarith

def antipode (x : Space) : Space := ⟨-x.1, by simpa using x.2⟩

@[simp] theorem antipode_pair (g b : Bool) (t : unitInterval) :
    antipode (pairParam g b t) = pairParam (!g) b t := by
  apply Subtype.ext
  cases g <;> cases b <;> simp [antipode, pairParam, pairVector, add_comm, add_left_comm, add_assoc]

@[simp] theorem antipode_antipode (x : Space) : antipode (antipode x) = x := by
  apply Subtype.ext
  simp [antipode]

@[simp] theorem height_antipode (x : Space) : beltHeight (antipode x) = -beltHeight x := by
  simp [antipode, beltHeight]
  ring

theorem lower_pair_locus (x : Space) :
    (∃ b : Bool, x ∈ (pairArc true b).1) ↔ beltHeight x = -1 := by
  constructor
  · rintro ⟨b, t, rfl⟩
    exact pair_height true b t
  · intro hx
    have hy : beltHeight (antipode x) = 1 := by simp [hx]
    obtain ⟨b, t, ht⟩ := (upper_pair_locus (antipode x)).mpr hy
    refine ⟨b, t, ?_⟩
    simpa using congrArg antipode ht

theorem parallel_graph : retainedGraph parallelSystem Finset.univ =
    {x : Space | beltHeight x = 1 ∨ beltHeight x = -1} := by
  ext x
  constructor
  · rintro (he | ⟨v, hv, rfl⟩)
    · obtain ⟨⟨g, b⟩, he⟩ := Set.mem_iUnion.mp he
      obtain ⟨_, t, rfl⟩ := Set.mem_iUnion.mp he
      cases g
      · exact Or.inl (pair_height false b t)
      · exact Or.inr (pair_height true b t)
    · rw [parallel_used] at hv
      have hv' : v = 0 ∨ v = 1 ∨ v = 3 ∨ v = 4 := by simpa using hv
      rcases hv' with rfl | rfl | rfl | rfl <;>
        norm_num [beltHeight, mark, markVector, PiLp.single_apply]
  · rintro (hx | hx)
    · obtain ⟨b, hb⟩ := (upper_pair_locus x).mpr hx
      exact Or.inl (Set.mem_iUnion.mpr ⟨(false, b),
        Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hb⟩⟩)
    · obtain ⟨b, hb⟩ := (lower_pair_locus x).mpr hx
      exact Or.inl (Set.mem_iUnion.mpr ⟨(true, b),
        Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hb⟩⟩)

theorem parallel_model_le_three (C : Certificate parallelSystem) : C.faceCount ≤ 3 := by
  have hl : ∀ e, ¬ (C.tamedSystem.arc e).Loop := by
    intro e
    exact ((parallelSystem.arc e).map_loop (isotopySlice C.motion 1)).not.mpr
      (parallel_no_loops e)
  have hb := C.complement.boundary_sum_le_edges C.tamed_tight hl
  have he := C.complement.euler
  have hv : C.tamedSystem.vertices.card = 4 := by
    change (usedMarks parallelSystem Finset.univ).card = 4
    rw [parallel_used]
    decide
  rw [hv] at he
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.reduceMul] at he hb
  rw [Finset.sum_sub_distrib] at he
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  have hcast : (∑ f, (C.complement.boundaryCount f : ℤ)) ≤ 4 := by exact_mod_cast hb
  omega

def beltPole : Space := by
  let v : Three := (Real.sqrt 2 / 2) • PiLp.single 2 0 1 +
    (Real.sqrt 2 / 2) • PiLp.single 2 1 1
  refine ⟨v, ?_⟩
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [v, Fin.sum_univ_succ, PiLp.single_apply]
    nlinarith
  have hn0 := norm_nonneg v
  simp only [Metric.mem_sphere, dist_zero_right]
  nlinarith

theorem sqrt_two_gt_one : 1 < Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

@[simp] theorem height_beltPole : beltHeight beltPole = Real.sqrt 2 := by
  simp [beltHeight, beltPole, PiLp.single_apply]

def zonePoint : Fin 3 → Space := ![beltPole, mark 2, antipode beltPole]

@[simp] theorem height_zonePoint (i : Fin 3) :
    beltHeight (zonePoint i) = ![Real.sqrt 2, 0, -Real.sqrt 2] i := by
  fin_cases i <;> simp [zonePoint, beltHeight, beltPole, antipode,
    mark, markVector, PiLp.single_apply] <;> ring

theorem zonePoint_off_graph (i : Fin 3) :
    zonePoint i ∈ (retainedGraph parallelSystem Finset.univ)ᶜ := by
  rw [parallel_graph]
  fin_cases i <;> simp [height_zonePoint] <;> nlinarith [sqrt_two_gt_one]

theorem zonePoint_face_exists (C : Certificate parallelSystem) (i : Fin 3) :
    ∃ f, zonePoint i ∈ C.face f := by
  have h := zonePoint_off_graph i
  rw [← C.faces_cover] at h
  exact Set.mem_iUnion.mp h

def zoneFace (C : Certificate parallelSystem) (i : Fin 3) : Fin C.faceCount :=
  Classical.choose (zonePoint_face_exists C i)

theorem zoneFace_mem (C : Certificate parallelSystem) (i : Fin 3) :
    zonePoint i ∈ C.face (zoneFace C i) := Classical.choose_spec (zonePoint_face_exists C i)

theorem face_no_cross (C : Certificate parallelSystem) (f : Fin C.faceCount)
    {x y : Space} (hx : x ∈ C.face f) (hy : y ∈ C.face f)
    (k : ℝ) (hk : k = 1 ∨ k = -1) :
    ¬ (beltHeight x < k ∧ k < beltHeight y) := by
  have hs : C.face f ⊆ {z | beltHeight z < k} ∪ {z | k < beltHeight z} := by
    intro z hz
    have hn : beltHeight z ≠ k := by
      intro he
      apply C.face_subset f hz
      rw [parallel_graph]
      exact hk.elim (fun h ↦ Or.inl (he.trans h)) (fun h ↦ Or.inr (he.trans h))
    exact lt_or_gt_of_ne hn
  have hd : Disjoint {z : Space | beltHeight z < k} {z | k < beltHeight z} := by
    apply Set.disjoint_left.mpr
    intro z h1 h2
    change beltHeight z < k at h1
    change k < beltHeight z at h2
    exact (lt_trans h2 h1).false
  rcases (C.face_connected f).isPreconnected.subset_or_subset
    (isOpen_lt beltHeight_continuous continuous_const)
    (isOpen_lt continuous_const beltHeight_continuous) hd hs with h | h
  · rintro ⟨_, hky⟩
    exact (lt_trans hky (h hy)).false
  · rintro ⟨hxk, _⟩
    exact (lt_trans (h hx) hxk).false

theorem zoneFace_injective (C : Certificate parallelSystem) : Function.Injective (zoneFace C) := by
  intro i j hij
  have hi := zoneFace_mem C i
  have hj : zonePoint j ∈ C.face (zoneFace C i) := hij.symm ▸ zoneFace_mem C j
  have h1 := face_no_cross C _ hi hj 1 (Or.inl rfl)
  have h2 := face_no_cross C _ hj hi 1 (Or.inl rfl)
  have h3 := face_no_cross C _ hi hj (-1) (Or.inr rfl)
  have h4 := face_no_cross C _ hj hi (-1) (Or.inr rfl)
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | solve | simp [height_zonePoint] at h1 h2 h3 h4
              <;> grind [sqrt_two_gt_one]

theorem parallel_model_count (C : Certificate parallelSystem) : C.faceCount = 3 := by
  have hlo := Fintype.card_le_of_injective (zoneFace C) (zoneFace_injective C)
  have hhi := parallel_model_le_three C
  simp only [Fintype.card_fin] at hlo
  omega

theorem zoneFace_surjective (C : Certificate parallelSystem) : Function.Surjective (zoneFace C) :=
  ((Fintype.bijective_iff_injective_and_card (zoneFace C)).mpr
    ⟨zoneFace_injective C, by simp [parallel_model_count C]⟩).2

def beltZone (i : Fin 3) : Set Space :=
  if i = 0 then {x | 1 < beltHeight x}
  else if i = 1 then {x | -1 < beltHeight x ∧ beltHeight x < 1}
  else {x | beltHeight x < -1}

theorem zoneFace_subset_zone (C : Certificate parallelSystem) (i : Fin 3) :
    C.face (zoneFace C i) ⊆ beltZone i := by
  intro x hx
  have hi := zoneFace_mem C i
  have h1 := face_no_cross C _ hx hi 1 (Or.inl rfl)
  have h2 := face_no_cross C _ hi hx 1 (Or.inl rfl)
  have h3 := face_no_cross C _ hx hi (-1) (Or.inr rfl)
  have h4 := face_no_cross C _ hi hx (-1) (Or.inr rfl)
  have hg := C.face_subset _ hx
  rw [parallel_graph] at hg
  change ¬ (beltHeight x = 1 ∨ beltHeight x = -1) at hg
  fin_cases i <;> simp [beltZone, height_zonePoint] at h1 h2 h3 h4 ⊢ <;>
    grind [sqrt_two_gt_one]

theorem beltZone_disjoint {i j : Fin 3} (h : i ≠ j) : Disjoint (beltZone i) (beltZone j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  fin_cases i <;> fin_cases j <;>
    first | exact h rfl | solve | simp [beltZone] at hi hj; grind

theorem zoneFace_set (C : Certificate parallelSystem) (i : Fin 3) :
    C.face (zoneFace C i) = beltZone i := by
  apply Set.Subset.antisymm (zoneFace_subset_zone C i)
  intro x hx
  have hg : x ∈ (retainedGraph parallelSystem Finset.univ)ᶜ := by
    rw [parallel_graph]
    fin_cases i <;> simp [beltZone] at hx ⊢ <;> grind
  rw [← C.faces_cover] at hg
  obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hg
  obtain ⟨j, rfl⟩ := zoneFace_surjective C f
  have he : j = i := by
    by_contra hn
    exact Set.disjoint_left.mp (beltZone_disjoint hn) (zoneFace_subset_zone C j hf) hx
  exact he ▸ hf

theorem middle_marks (C : Certificate parallelSystem) (v : Mark) :
    mark v ∈ C.face (zoneFace C 1) ↔ v = 2 ∨ v = 5 := by
  constructor
  · intro hv
    have hvn := C.face_subset _ hv
    simp only [Set.mem_compl_iff, mark_mem_retainedGraph, parallel_used] at hvn
    fin_cases v <;> simp_all
  · intro hv
    have hheight : beltHeight (mark v) = 0 := by
      rcases hv with rfl | rfl <;> norm_num [beltHeight, mark, markVector, PiLp.single_apply]
    have hvn : mark v ∈ (retainedGraph parallelSystem Finset.univ)ᶜ := by
      rw [parallel_graph]
      simp [hheight]
    rw [← C.faces_cover] at hvn
    obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hvn
    obtain ⟨i, rfl⟩ := zoneFace_surjective C f
    have h1 := face_no_cross C _ hf (zoneFace_mem C i) 1 (Or.inl rfl)
    have h2 := face_no_cross C _ (zoneFace_mem C i) hf (-1) (Or.inr rfl)
    fin_cases i
    · simp [hheight, height_zonePoint] at h1 <;> linarith [sqrt_two_gt_one]
    · exact hf
    · simp [hheight, height_zonePoint] at h2 <;> linarith [sqrt_two_gt_one]

theorem cap_marks_empty (C : Certificate parallelSystem) (v : Mark) :
    mark v ∉ C.face (zoneFace C 0) ∧ mark v ∉ C.face (zoneFace C 2) := by
  have hmid : ∀ f, mark v ∈ C.face f → f = zoneFace C 1 := by
    intro f hf
    have hvn := C.face_subset f hf
    simp only [Set.mem_compl_iff, mark_mem_retainedGraph, parallel_used] at hvn
    have hv : v = 2 ∨ v = 5 := by fin_cases v <;> simp_all
    have hm := (middle_marks C v).mpr hv
    by_contra hn
    exact Set.disjoint_left.mp (C.faces_disjoint f _ hn) hf hm
  constructor <;> intro h
  · have he := zoneFace_injective C (hmid _ h)
    norm_num at he
  · have he := zoneFace_injective C (hmid _ h)
    norm_num at he

theorem parallel_model_mark_allocation (C : Certificate parallelSystem) :
    ∃ r₀ r₁ r₂ : C.complement.Regions Finset.univ,
      Budget.Map.inside r₀.1 = ∅ ∧ Budget.Map.inside r₁.1 = {2, 5} ∧
        Budget.Map.inside r₂.1 = ∅ ∧ r₀ ≠ r₁ ∧ r₁ ≠ r₂ ∧ r₀ ≠ r₂ := by
  let R := fun i : Fin 3 ↦ C.complement.fullRegionEquiv (zoneFace C i)
  have hr (i : Fin 3) (v : Mark) : v ∈ Budget.Map.inside (R i).1 ↔
      mark v ∈ C.face (zoneFace C i) := by
    simpa [Budget.Map.inside, R] using C.fullDictionary_marks (R i) v
  refine ⟨R 0, R 1, R 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext v
    rw [hr]
    simp [(cap_marks_empty C v).1]
  · ext v
    rw [hr]
    simpa only [
      Finset.mem_insert, Finset.mem_singleton] using middle_marks C v
  · ext v
    rw [hr]
    simp [(cap_marks_empty C v).2]
  all_goals
    intro h
    have hh := zoneFace_injective C (C.complement.fullRegionEquiv.injective h)
    norm_num at hh

end Topo.RealRibbon.Examples
