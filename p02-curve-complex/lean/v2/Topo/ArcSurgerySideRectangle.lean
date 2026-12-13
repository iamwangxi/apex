import Topo.ArcSurgerySidePanelShrink

/-! A continuous embedded rectangle in the sphere is an actual disk patch.
Its four sides and its open rectangle are identified explicitly. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.Rect
open ClassicalInputs Topo.PLBigonSurgery

def inside : Set Rectangle := Set.Ioo 0 1 ×ˢ Set.Ioo 0 1
def boundary : Set Rectangle := Set.univ \ inside

def lower : C(unitInterval, Rectangle) :=
  ⟨fun t ↦
    (⟨min (2 * (t : ℝ)) 1, le_min (by linarith [t.2.1]) (by norm_num), min_le_right _ _⟩,
      ⟨max (2 * (t : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) (by norm_num)⟩), by
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop⟩

def upper : C(unitInterval, Rectangle) :=
  ⟨Prod.swap ∘ lower, continuous_swap.comp lower.continuous⟩

@[simp] theorem lower_zero : lower 0 = (0, 0) := by
  apply Prod.ext <;> apply Subtype.ext <;> norm_num [lower]

@[simp] theorem lower_one : lower 1 = (1, 1) := by
  apply Prod.ext <;> apply Subtype.ext <;> norm_num [lower]

@[simp] theorem upper_zero : upper 0 = (0, 0) := by simp [upper]
@[simp] theorem upper_one : upper 1 = (1, 1) := by simp [upper]

theorem lower_sum (t : unitInterval) : (lower t).1.1 + (lower t).2.1 = 2 * (t : ℝ) := by
  change min (2 * (t : ℝ)) 1 + max (2 * (t : ℝ) - 1) 0 = _
  by_cases ht : 2 * (t : ℝ) ≤ 1
  · rw [min_eq_left ht, max_eq_right (by linarith)]
    ring
  · rw [min_eq_right (not_le.mp ht).le, max_eq_left (by linarith)]
    ring

theorem lower_injective : Function.Injective lower := by
  intro s t he
  have h := congrArg (fun p : Rectangle ↦ p.1.1 + p.2.1) he
  rw [lower_sum, lower_sum] at h
  exact Subtype.ext (by linarith)

theorem upper_injective : Function.Injective upper :=
  Prod.swap_injective.comp lower_injective

theorem mem_lower (p : Rectangle) : p ∈ Set.range lower ↔ p.2 = 0 ∨ p.1 = 1 := by
  constructor
  · rintro ⟨t, rfl⟩
    by_cases ht : 2 * (t : ℝ) ≤ 1
    · left
      apply Subtype.ext
      change max (2 * (t : ℝ) - 1) 0 = 0
      rw [max_eq_right (by linarith)]
    · right
      apply Subtype.ext
      change min (2 * (t : ℝ)) 1 = 1
      rw [min_eq_right (not_le.mp ht).le]
  · intro hp
    let t : unitInterval := ⟨((p.1 : ℝ) + (p.2 : ℝ)) / 2, by
      constructor <;> linarith [p.1.2.1, p.1.2.2, p.2.2.1, p.2.2.2]⟩
    have ht : 2 * (t : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) := by dsimp [t]; ring
    refine ⟨t, ?_⟩
    apply Prod.ext <;> apply Subtype.ext
    · change min (2 * (t : ℝ)) 1 = (p.1 : ℝ)
      rw [ht]
      rcases hp with hp | hp
      · rw [hp]
        simpa using min_eq_left p.1.2.2
      · rw [hp]
        exact min_eq_right (by change (1 : ℝ) ≤ 1 + (p.2 : ℝ); linarith [p.2.2.1])
    · change max (2 * (t : ℝ) - 1) 0 = (p.2 : ℝ)
      rw [ht]
      rcases hp with hp | hp
      · rw [hp]
        exact max_eq_right (by change (p.1 : ℝ) + 0 - 1 ≤ 0; linarith [p.1.2.2])
      · rw [hp]
        have he : (1 : ℝ) + (p.2 : ℝ) - 1 = p.2 := by ring
        change max (1 + (p.2 : ℝ) - 1) 0 = (p.2 : ℝ)
        rw [he, max_eq_left p.2.2.1]

theorem mem_upper (p : Rectangle) : p ∈ Set.range upper ↔ p.1 = 0 ∨ p.2 = 1 := by
  have he : p ∈ Set.range upper ↔ Prod.swap p ∈ Set.range lower := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by simpa [upper] using congrArg Prod.swap ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by simpa [upper] using congrArg Prod.swap ht⟩
  exact he.trans (mem_lower (Prod.swap p))

theorem lower_upper_meet : Set.range lower ∩ Set.range upper = {lower 0, lower 1} := by
  ext p
  rw [lower_zero, lower_one]
  constructor
  · rintro ⟨hl, hu⟩
    rcases (mem_lower p).mp hl with hl | hl <;>
      rcases (mem_upper p).mp hu with hu | hu
    · left
      exact Prod.ext hu hl
    · exact False.elim (zero_ne_one (hl.symm.trans hu))
    · exact False.elim (zero_ne_one (hu.symm.trans hl))
    · right
      exact Set.mem_singleton_iff.mpr (Prod.ext hl hu)
  · rintro (rfl | rfl) <;> constructor
    · exact ⟨0, lower_zero⟩
    · exact ⟨0, upper_zero⟩
    · exact ⟨1, lower_one⟩
    · exact ⟨1, upper_one⟩

theorem boundary_eq : boundary = Set.range lower ∪ Set.range upper := by
  ext p
  change (p ∈ Set.univ \ inside) ↔ _
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union]
  constructor
  · intro hn
    by_cases hl : p.2 = 0 ∨ p.1 = 1
    · exact Or.inl ((mem_lower p).mpr hl)
    by_cases hu : p.1 = 0 ∨ p.2 = 1
    · exact Or.inr ((mem_upper p).mpr hu)
    exfalso
    apply hn
    refine ⟨⟨unitInterval.pos_iff_ne_zero.mpr (fun h ↦ hu (Or.inl h)),
      unitInterval.lt_one_iff_ne_one.mpr (fun h ↦ hl (Or.inr h))⟩,
      ⟨unitInterval.pos_iff_ne_zero.mpr (fun h ↦ hl (Or.inl h)),
        unitInterval.lt_one_iff_ne_one.mpr (fun h ↦ hu (Or.inr h))⟩⟩
  · rintro (hl | hu) hp
    · rcases (mem_lower p).mp hl with h | h
      · exact hp.2.1.ne' h
      · exact hp.1.2.ne h
    · rcases (mem_upper p).mp hu with h | h
      · exact hp.1.1.ne' h
      · exact hp.2.2.ne h

theorem inside_closure : closure inside = Set.univ := by
  have hicc : Set.Icc (0 : unitInterval) 1 = Set.univ := by
    ext t
    simp only [Set.mem_Icc, Set.mem_univ, iff_true]
    exact t.2
  rw [inside, closure_prod_eq]
  simp only [closure_Ioo zero_ne_one, hicc, Set.univ_prod_univ]

theorem inside_connected : IsConnected inside :=
  (isConnected_Ioo (by norm_num : (0 : unitInterval) < 1)).prod
    (isConnected_Ioo (by norm_num : (0 : unitInterval) < 1))

theorem interior_image_open (hJ : JordanSchoenflies) (f : C(Rectangle, Space))
    (hfi : Function.Injective f) : IsOpen (f '' inside) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨p, hp, rfl⟩
  let d : ℝ := min (min (p.1 : ℝ) (1 - (p.1 : ℝ)))
    (min (p.2 : ℝ) (1 - (p.2 : ℝ)))
  have hpa : 0 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 := hp.1
  have hpb : 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1 := hp.2
  have hd : 0 < d := lt_min (lt_min hpa.1 (by linarith [hpa.2]))
    (lt_min hpb.1 (by linarith [hpb.2]))
  let ε := d / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεd : ε < d := by dsimp [ε]; linarith
  have hεa : ε < (p.1 : ℝ) := hεd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hεa' : ε < 1 - (p.1 : ℝ) := hεd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hεb : ε < (p.2 : ℝ) := hεd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεb' : ε < 1 - (p.2 : ℝ) := hεd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcoord : ∀ z : GenusTwo.Disk,
      0 < (p.1 : ℝ) + ε * z.1.re ∧ (p.1 : ℝ) + ε * z.1.re < 1 ∧
      0 < (p.2 : ℝ) + ε * z.1.im ∧ (p.2 : ℝ) + ε * z.1.im < 1 := by
    intro z
    have hx := (Complex.abs_re_le_norm z.1).trans (mem_closedBall_zero_iff.mp z.2)
    have hy := (Complex.abs_im_le_norm z.1).trans (mem_closedBall_zero_iff.mp z.2)
    exact ⟨by nlinarith [(abs_le.mp hx).1], by nlinarith [(abs_le.mp hx).2],
      by nlinarith [(abs_le.mp hy).1], by nlinarith [(abs_le.mp hy).2]⟩
  let r : C(GenusTwo.Disk, Rectangle) :=
    ⟨fun z ↦ (⟨(p.1 : ℝ) + ε * z.1.re, (hcoord z).1.le, (hcoord z).2.1.le⟩,
      ⟨(p.2 : ℝ) + ε * z.1.im, (hcoord z).2.2.1.le, (hcoord z).2.2.2.le⟩), by
      apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop⟩
  have hri : Function.Injective r := by
    intro z w he
    have hx := congrArg (fun q : Rectangle ↦ q.1.1) he
    have hy := congrArg (fun q : Rectangle ↦ q.2.1) he
    change (p.1 : ℝ) + ε * z.1.re = (p.1 : ℝ) + ε * w.1.re at hx
    change (p.2 : ℝ) + ε * z.1.im = (p.2 : ℝ) + ε * w.1.im at hy
    exact Subtype.ext (Complex.ext (by nlinarith) (by nlinarith))
  have hr0 : r ⟨0, by simp⟩ = p := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [r]
  let F := f.comp r
  refine ⟨F '' SurfaceCurves.diskInterior, ?_,
    GenusTwoPreimages.sphere_embedded_disk_interior_open hJ F (hfi.comp hri), ?_⟩
  · rintro z ⟨u, _, rfl⟩
    exact ⟨r u, ⟨⟨(hcoord u).1, (hcoord u).2.1⟩, (hcoord u).2.2⟩, rfl⟩
  · exact ⟨⟨0, by simp⟩, by change ‖(0 : ℂ)‖ < 1; simp, by change f (r _) = f p; rw [hr0]⟩

theorem diskPatch_of_embedding (hJ : JordanSchoenflies) (f : C(Rectangle, Space))
    (hfi : Function.Injective f) :
    Nonempty (DiskPatch (Set.range f)) ∧ interior (Set.range f) = f '' inside ∧
      frontier (Set.range f) = f '' boundary := by
  have hemb := f.continuous.isClosedEmbedding hfi
  have hcl : closure (f '' inside) = Set.range f := by
    rw [hemb.closure_image_eq, inside_closure, Set.image_univ]
  have hopen := interior_image_open hJ f hfi
  let l := f.comp lower
  let u := f.comp upper
  have hmeet : Set.range l ∩ Set.range u = {l 0, l 1} := by
    change Set.range (f ∘ lower) ∩ Set.range (f ∘ upper) = _
    rw [Set.range_comp, Set.range_comp, ← Set.image_inter hfi, lower_upper_meet, Set.image_pair]
    rfl
  have hfr : frontier (f '' inside) = Set.range l ∪ Set.range u := by
    rw [hopen.frontier_eq, hcl, ← Set.image_univ, ← Set.image_sdiff hfi, ← boundary,
      boundary_eq, Set.image_union, ← Set.range_comp, ← Set.range_comp]
    rfl
  obtain ⟨hP, hI, hF⟩ := Topo.PLBigonSurgery.diskPatch_of_region hJ (hfi.comp lower_injective)
    (hfi.comp upper_injective) (by simp [l, u]) (by simp [l, u]) hmeet hopen
      (inside_connected.image f f.continuous.continuousOn) hfr
  rw [hcl] at hP hI hF
  refine ⟨hP, hI, ?_⟩
  rw [boundary_eq, Set.image_union, ← Set.range_comp, ← Set.range_comp]
  exact hF

end Topo.MarkedSphere.ArcSurgeryTaskSide.Rect
