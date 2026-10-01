import Topo.RibbonCertificate
import Topo.RibbonExtremeRegions
import Topo.ClassicalInputExamples

/-! Actual sphere subsets for the empty and one-loop sanity checks. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.RealRibbon.Examples
open MarkedSphere ClassicalInputs

def loopVector (z : Circle) : Three :=
  ((9 + 16 * (z : ℂ).re) / 25) • PiLp.single 2 0 1 +
  ((12 - 12 * (z : ℂ).re) / 25) • PiLp.single 2 1 1 +
  (4 * (z : ℂ).im / 5) • PiLp.single 2 2 1

@[simp] theorem loopVector_zero (z : Circle) : loopVector z 0 =
    (9 + 16 * (z : ℂ).re) / 25 := by simp [loopVector, PiLp.single_apply]
@[simp] theorem loopVector_one (z : Circle) : loopVector z 1 =
    (12 - 12 * (z : ℂ).re) / 25 := by simp [loopVector, PiLp.single_apply]
@[simp] theorem loopVector_two (z : Circle) : loopVector z 2 =
    4 * (z : ℂ).im / 5 := by simp [loopVector, PiLp.single_apply]

theorem loopVector_norm (z : Circle) : ‖loopVector z‖ = 1 := by
  have hz := Circle.normSq_coe z
  rw [Complex.normSq_apply] at hz
  have hs : ‖loopVector z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_succ, loopVector_zero, loopVector_one, loopVector_two]
    norm_num
    nlinarith
  nlinarith [norm_nonneg (loopVector z)]

def loopParam (z : Circle) : Space := ⟨loopVector z, by simp [loopVector_norm]⟩

theorem loopParam_continuous : Continuous loopParam := by
  apply Continuous.subtype_mk
  unfold loopVector
  fun_prop

theorem loopParam_injective : Function.Injective loopParam := by
  intro z w h
  have hv := congrArg Subtype.val h
  have h0 := congrArg (fun x : Three ↦ x 0) hv
  have h2 := congrArg (fun x : Three ↦ x 2) hv
  change loopVector z 0 = loopVector w 0 at h0
  change loopVector z 2 = loopVector w 2 at h2
  simp only [loopVector_zero, loopVector_two] at h0 h2
  apply Circle.ext
  apply Complex.ext <;> linarith

@[simp] theorem loopParam_one : loopParam 1 = mark 0 := by
  apply Subtype.ext
  ext i
  fin_cases i <;> norm_num [loopParam, loopVector, mark, markVector, PiLp.single_apply]

def height (x : Space) : ℝ := 3 * x.1 0 + 4 * x.1 1 - 3

theorem height_continuous : Continuous height := by unfold height; fun_prop

@[simp] theorem height_loopParam (z : Circle) : height (loopParam z) = 0 := by
  simp only [height, loopParam, loopVector_zero, loopVector_one]
  ring

theorem loopParam_avoids (z : Circle) (hz : z ≠ 1) : loopParam z ∉ marks := by
  rintro ⟨v, hv⟩
  have hh : height (mark v) = 0 := hv.symm ▸ height_loopParam z
  have he : v = 0 := by
    fin_cases v <;> first | rfl | norm_num [height, mark, markVector, PiLp.single_apply] at hh
  subst v
  exact hz (loopParam_injective (hv.symm.trans loopParam_one.symm))

def loopWitness : CircleWitness (Set.range loopParam) where
  base := 0
  param := loopParam
  continuous := loopParam_continuous
  injective := loopParam_injective
  image := rfl
  based := loopParam_one
  avoids := loopParam_avoids

def loopArc : Arc := ⟨Set.range loopParam, Or.inr ⟨loopWitness⟩⟩
def loopSystem : ArcSystem Unit := singleSystem loopArc

@[simp] theorem loop_ends : loopArc.ends = {0} := loopWitness.endpoints

theorem loop_range_height : Set.range loopParam = {x : Space | height x = 0} := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact height_loopParam z
  · intro hx
    let r : ℝ := (25 * x.1 0 - 9) / 16
    let s : ℝ := 5 * x.1 2 / 4
    have hnorm : (x.1 0)^2 + (x.1 1)^2 + (x.1 2)^2 = 1 := by
      have hn : ‖x.1‖ = 1 := by simpa using x.2
      have hs := EuclideanSpace.real_norm_sq_eq x.1
      simpa [Fin.sum_univ_succ, hn, add_assoc] using hs.symm
    have hy : x.1 1 = (3 - 3 * x.1 0) / 4 := by
      change 3 * x.1 0 + 4 * x.1 1 - 3 = 0 at hx
      linarith
    have hrs : r^2 + s^2 = 1 := by
      rw [hy] at hnorm
      dsimp [r, s]
      nlinarith
    let z : Circle := ⟨⟨r, s⟩, by
      apply mem_sphere_zero_iff_norm.mpr
      have hns : ‖(⟨r, s⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [hrs]
      nlinarith [norm_nonneg (⟨r, s⟩ : ℂ)]⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [loopParam, loopVector, z, r, s, PiLp.single_apply] <;> linarith

def positiveSide : Set Space := {x | 0 < height x}
def negativeSide : Set Space := {x | height x < 0}

theorem sign_sides_open : IsOpen positiveSide ∧ IsOpen negativeSide :=
  ⟨isOpen_lt continuous_const height_continuous, isOpen_lt height_continuous continuous_const⟩

theorem sign_sides_disjoint : Disjoint positiveSide negativeSide := by
  apply Set.disjoint_left.mpr
  intro x hp hn
  change 0 < height x at hp
  change height x < 0 at hn
  exact (lt_trans hp hn).false

theorem sign_sides_cover : positiveSide ∪ negativeSide = (Set.range loopParam)ᶜ := by
  rw [loop_range_height]
  ext x
  simp only [positiveSide, negativeSide, Set.mem_union, Set.mem_setOf_eq, Set.mem_compl_iff]
  exact ⟨fun h ↦ by rcases h with h | h <;> linarith, fun h ↦ by
    rcases lt_or_gt_of_ne h with h | h
    · exact Or.inr h
    · exact Or.inl h⟩

@[simp] theorem mark_positive (v : Mark) : mark v ∈ positiveSide ↔ v = 1 := by
  fin_cases v <;> norm_num [positiveSide, height, mark, markVector, PiLp.single_apply]

@[simp] theorem mark_negative (v : Mark) : mark v ∈ negativeSide ↔ v ≠ 0 ∧ v ≠ 1 := by
  fin_cases v <;> norm_num [negativeSide, height, mark, markVector, PiLp.single_apply]

theorem jordan_signs (J : JordanSides (Set.range loopParam)) :
    ∃ bp bn : Bool, bp ≠ bn ∧ J.side bp = positiveSide ∧ J.side bn = negativeSide := by
  have hsign (b : Bool) : J.side b ⊆ positiveSide ∨ J.side b ⊆ negativeSide :=
    (J.connected_side b).isPreconnected.subset_or_subset sign_sides_open.1
      sign_sides_open.2 sign_sides_disjoint (by
        rw [sign_sides_cover]
        intro x hx
        rw [← J.cover]
        cases b
        · exact Or.inl hx
        · exact Or.inr hx)
  have hp : mark 1 ∈ J.side false ∪ J.side true := by
    rw [J.cover, ← sign_sides_cover]
    exact Or.inl ((mark_positive 1).mpr rfl)
  have hn : mark 3 ∈ J.side false ∪ J.side true := by
    rw [J.cover, ← sign_sides_cover]
    exact Or.inr ((mark_negative 3).mpr (by decide))
  have hchoose (x : Space) (hx : x ∈ J.side false ∪ J.side true) : ∃ b, x ∈ J.side b := by
    rcases hx with hx | hx
    · exact ⟨false, hx⟩
    · exact ⟨true, hx⟩
  obtain ⟨bp, hbp⟩ := hchoose _ hp
  obtain ⟨bn, hbn⟩ := hchoose _ hn
  have hpos : J.side bp ⊆ positiveSide := (hsign bp).resolve_right (fun h ↦ by
    have hm := h hbp
    norm_num at hm)
  have hneg : J.side bn ⊆ negativeSide := (hsign bn).resolve_left (fun h ↦ by
    have hm := h hbn
    norm_num at hm)
  have hne : bp ≠ bn := by
    intro h
    exact Set.disjoint_left.mp sign_sides_disjoint (hpos hbp) (hneg (h ▸ hbp))
  have hall : ∀ b : Bool, b = bp ∨ b = bn := by
    intro b
    cases bp <;> cases bn <;> cases b <;> simp_all
  refine ⟨bp, bn, hne, Set.Subset.antisymm hpos ?_, Set.Subset.antisymm hneg ?_⟩
  · intro x hx
    have hx' : x ∈ J.side false ∪ J.side true := by
      rw [J.cover, ← sign_sides_cover]
      exact Or.inl hx
    obtain ⟨b, hb⟩ := hchoose _ hx'
    rcases hall b with rfl | rfl
    · exact hb
    · exact False.elim (Set.disjoint_left.mp sign_sides_disjoint hx (hneg hb))
  · intro x hx
    have hx' : x ∈ J.side false ∪ J.side true := by
      rw [J.cover, ← sign_sides_cover]
      exact Or.inr hx
    obtain ⟨b, hb⟩ := hchoose _ hx'
    rcases hall b with rfl | rfl
    · exact False.elim (Set.disjoint_left.mp sign_sides_disjoint (hpos hb) hx)
    · exact hb

theorem loop_essential (c2 : JordanSchoenflies) : Essential loopArc.1 := by
  obtain ⟨J⟩ := c2 ⟨loopParam, loopParam_continuous⟩ loopParam_injective
  change JordanSides (Set.range loopParam) at J
  obtain ⟨bp, bn, hne, hp, hn⟩ := jordan_signs J
  have hall : ∀ b : Bool, b = bp ∨ b = bn := by
    intro b
    cases bp <;> cases bn <;> cases b <;> simp_all
  rintro ⟨D⟩
  obtain ⟨x, hx⟩ := D.connected_U.nonempty
  have hxc : x ∈ (Set.range loopParam)ᶜ := D.complement ▸ Or.inl hx
  rw [← J.cover] at hxc
  have heq (b : Bool) (hb : x ∈ J.side b) : D.U = J.side b :=
    (D.component_U hx).symm.trans (J.component b hb)
  have hmark (b : Bool) : ∃ v : Mark, mark v ∈ J.side b ∧ mark v ∉ loopArc.1 := by
    rcases hall b with rfl | rfl
    · refine ⟨1, hp.symm ▸ ((mark_positive 1).mpr rfl), ?_⟩
      change mark 1 ∉ Set.range loopParam
      rw [loop_range_height]
      norm_num [height, mark, markVector, PiLp.single_apply]
    · refine ⟨3, hn.symm ▸ ((mark_negative 3).mpr (by decide)), ?_⟩
      change mark 3 ∉ Set.range loopParam
      rw [loop_range_height]
      norm_num [height, mark, markVector, PiLp.single_apply]
  rcases hxc with hxf | hxt
  · obtain ⟨v, hv, hvn⟩ := hmark false
    exact hvn (D.no_marks ⟨subset_closure ((heq false hxf).symm ▸ hv), ⟨v, rfl⟩⟩)
  · obtain ⟨v, hv, hvn⟩ := hmark true
    exact hvn (D.no_marks ⟨subset_closure ((heq true hxt).symm ▸ hv), ⟨v, rfl⟩⟩)

theorem sign_sides_connected (c2 : JordanSchoenflies) :
    IsConnected positiveSide ∧ IsConnected negativeSide := by
  obtain ⟨J⟩ := c2 ⟨loopParam, loopParam_continuous⟩ loopParam_injective
  change JordanSides (Set.range loopParam) at J
  obtain ⟨bp, bn, _, hp, hn⟩ := jordan_signs J
  exact ⟨hp ▸ J.connected_side bp, hn ▸ J.connected_side bn⟩

def signSide (b : Bool) : Set Space := if b then negativeSide else positiveSide

theorem sign_component (c2 : JordanSchoenflies) (b : Bool) {x : Space}
    (hx : x ∈ signSide b) : connectedComponentIn (Set.range loopParam)ᶜ x = signSide b := by
  cases b
  · exact component_of_two_regions sign_sides_open.1 sign_sides_open.2
      (sign_sides_connected c2).1 sign_sides_disjoint sign_sides_cover hx
  · exact component_of_two_regions sign_sides_open.2 sign_sides_open.1
      (sign_sides_connected c2).2 sign_sides_disjoint.symm
      ((Set.union_comm _ _).trans sign_sides_cover) hx

def loopComponentEquiv (c2 : JordanSchoenflies) :
    Bool ≃ Components (Set.range loopParam)ᶜ :=
  Equiv.ofBijective (fun b ↦ ⟨signSide b, by
    have hn : (signSide b).Nonempty := by
      cases b
      · exact (sign_sides_connected c2).1.nonempty
      · exact (sign_sides_connected c2).2.nonempty
    obtain ⟨x, hx⟩ := hn
    refine ⟨x, ?_, sign_component c2 b hx⟩
    rw [← sign_sides_cover]
    cases b
    · exact Or.inl hx
    · exact Or.inr hx⟩) ⟨by
      intro b d h
      have he : signSide b = signSide d := congrArg Subtype.val h
      have hp : mark 1 ∈ positiveSide := (mark_positive 1).mpr rfl
      have hn : mark 1 ∉ negativeSide := by simp
      cases b <;> cases d
      · rfl
      · change positiveSide = negativeSide at he
        exact False.elim (hn (he ▸ hp))
      · change negativeSide = positiveSide at he
        exact False.elim (hn (he.symm ▸ hp))
      · rfl, by
      rintro ⟨C, x, hx, hC⟩
      rw [← sign_sides_cover] at hx
      rcases hx with hp | hn
      · exact ⟨false, Subtype.ext ((sign_component c2 false hp).symm.trans hC)⟩
      · exact ⟨true, Subtype.ext ((sign_component c2 true hn).symm.trans hC)⟩⟩

@[simp] theorem loopComponentEquiv_set (c2 : JordanSchoenflies) (b : Bool) :
    (loopComponentEquiv c2 b).1 = signSide b := rfl

theorem loop_graph : retainedGraph loopSystem Finset.univ = Set.range loopParam := by
  have huv : usedMarks loopSystem Finset.univ = {0} := by
    ext v
    simp [usedMarks, loopSystem, singleSystem, loop_ends]
  ext x
  constructor
  · rintro (hx | ⟨v, hv, rfl⟩)
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hx
      obtain ⟨_, he⟩ := Set.mem_iUnion.mp he
      exact he
    · have hv0 : v = 0 := by simpa only [huv, Finset.mem_coe, Finset.mem_singleton] using hv
      subst v
      exact ⟨1, loopParam_one⟩
  · intro hx
    exact Or.inl (Set.mem_iUnion.mpr ⟨(), Set.mem_iUnion.mpr ⟨Finset.mem_univ _, hx⟩⟩)

theorem loop_model_count (c2 : JordanSchoenflies) (C : Certificate loopSystem) :
    C.faceCount = 2 := by
  have hd := C.componentEquiv
  rw [loop_graph] at hd
  have e := hd.trans (loopComponentEquiv c2).symm
  simpa using Fintype.card_congr e

theorem loop_model_faces (c2 : JordanSchoenflies) (C : Certificate loopSystem) :
    ∃ fp fn, C.face fp = positiveSide ∧ C.face fn = negativeSide := by
  have hp : mark 1 ∈ (retainedGraph loopSystem Finset.univ)ᶜ := by
    rw [loop_graph, ← sign_sides_cover]
    exact Or.inl ((mark_positive 1).mpr rfl)
  have hn : mark 3 ∈ (retainedGraph loopSystem Finset.univ)ᶜ := by
    rw [loop_graph, ← sign_sides_cover]
    exact Or.inr ((mark_negative 3).mpr (by decide))
  rw [← C.faces_cover] at hp hn
  obtain ⟨fp, hfp⟩ := Set.mem_iUnion.mp hp
  obtain ⟨fn, hfn⟩ := Set.mem_iUnion.mp hn
  have hcp := C.component fp hfp
  have hcn := C.component fn hfn
  rw [loop_graph, sign_component c2 false ((mark_positive 1).mpr rfl)] at hcp
  rw [loop_graph, sign_component c2 true ((mark_negative 3).mpr (by decide))] at hcn
  exact ⟨fp, fn, hcp.symm, hcn.symm⟩

theorem loop_model_mark_allocation (c2 : JordanSchoenflies) (C : Certificate loopSystem) :
    ∃ rp rn : C.complement.Regions Finset.univ,
      Budget.Map.inside rp.1 = {1} ∧ Budget.Map.inside rn.1 = {2, 3, 4, 5} ∧ rp ≠ rn := by
  obtain ⟨fp, fn, hp, hn⟩ := loop_model_faces c2 C
  let rp := C.complement.fullRegionEquiv fp
  let rn := C.complement.fullRegionEquiv fn
  have hrp (v : Mark) : v ∈ Budget.Map.inside rp.1 ↔ v = 1 := by
    simpa [Budget.Map.inside, rp, hp] using C.fullDictionary_marks rp v
  have hrn (v : Mark) : v ∈ Budget.Map.inside rn.1 ↔ v ≠ 0 ∧ v ≠ 1 := by
    simpa [Budget.Map.inside, rn, hn] using C.fullDictionary_marks rn v
  refine ⟨rp, rn, ?_, ?_, ?_⟩
  · ext v
    simpa using hrp v
  · ext v
    fin_cases v <;> simp [hrn]
  · intro h
    have hv : (1 : Mark) ∈ Budget.Map.inside rn.1 := h ▸ (hrp 1).mpr rfl
    exact (hrn 1).mp hv |>.2 rfl

theorem loop_model_all_Q (C : Certificate loopSystem) (Q : Finset Unit) :
    ∃ D : C.complement.Regions Q ≃ Components (retainedGraph C.tamedSystem Q)ᶜ,
      ∀ r, (D r).1 = C.complement.realize r.1 :=
  C.complement.dictionary_all_subsingleton C.tamed_tight Q

theorem empty_model_count (C : Certificate emptySystem) : C.faceCount = 1 := by
  have he := C.complement.ribbon_euler C.tamed_tight
  simp [Budget.Map.used, Budget.Map.boundaryCount, Budget.Map.orbit] at he
  omega

theorem empty_model_marks (C : Certificate emptySystem)
    (r : C.complement.Regions ∅) (v : Mark) : v ∈ Budget.Map.inside r.1 := by
  have hr := (C.complement.empty_region_iff C.tamed_tight r.1).mp r.2
  simp [Budget.Map.inside, hr]

end Topo.RealRibbon.Examples
