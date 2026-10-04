import Topo.BranchedArcLiftCoverTopology

/-! Lifting an interval with branched endpoints, using HL only on its
strict interior, then using the closed projection and singleton fibers
for the extension. Endpoint extension is proved, not a new input. -/
noncomputable section
open Set Topology Filter

namespace Topo.GenusTwoCoverInputs

/-- A closed map controls all lifts at a point with a singleton fiber. -/
theorem continuousAt_of_singleton_fiber
    {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace A]
    {p : X → Y} (hc : IsClosedMap p) {f : A → X} {a : A}
    (hf : ContinuousAt (p ∘ f) a)
    (hu : ∀ x, p x = p (f a) → x = f a) : ContinuousAt f a := by
  intro U hU
  obtain ⟨V, hVU, hV, haV⟩ := mem_nhds_iff.mp hU
  have hb : p (f a) ∈ (p '' Vᶜ)ᶜ := by
    rintro ⟨x, hx, he⟩
    exact hx ((hu x he).symm ▸ haV)
  have hn := hf.preimage_mem_nhds ((hc _ hV.isClosed_compl).isOpen_compl.mem_nhds hb)
  apply mem_of_superset hn
  intro t ht
  apply hVU
  by_contra hv
  exact ht ⟨f t, hv, rfl⟩

abbrev OpenInterval := Set.Ioo (0 : ℝ) 1

def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

def contractParameter (t : unitInterval) (s : OpenInterval) : unitInterval :=
  ⟨(1 - (t : ℝ)) / 2 + (t : ℝ) * (s : ℝ), by
    constructor
    · exact add_nonneg (div_nonneg (sub_nonneg.mpr t.2.2) (by norm_num))
        (mul_nonneg t.2.1 s.2.1.le)
    · have h := mul_le_mul_of_nonneg_left s.2.2.le t.2.1
      nlinarith [t.2.2]⟩

theorem contractParameter_strict (t : unitInterval) (s : OpenInterval) :
    0 < (contractParameter t s : ℝ) ∧ (contractParameter t s : ℝ) < 1 := by
  change 0 < (1 - (t : ℝ)) / 2 + (t : ℝ) * (s : ℝ) ∧
    (1 - (t : ℝ)) / 2 + (t : ℝ) * (s : ℝ) < 1
  by_cases ht : (t : ℝ) = 1
  · simp only [ht, sub_self, zero_div, one_mul, zero_add]
    exact s.2
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht
  have hm := mul_nonneg t.2.1 s.2.1.le
  have hM := mul_le_mul_of_nonneg_left s.2.2.le t.2.1
  constructor <;> nlinarith

/-- The endpoints may coincide; only the interior avoids every mark. -/
theorem interval_lift (C : Cover) (hL : UnbranchedHomotopyLifting)
    (a : C(unitInterval, Sphere))
    (ha : ∀ s, s ≠ 0 → s ≠ 1 → a s ∉ MarkedSphere.marks)
    (j k : MarkedSphere.Mark) (h0 : a 0 = MarkedSphere.mark j)
    (h1 : a 1 = MarkedSphere.mark k) :
    ∃ f : C(unitInterval, GenusTwo.Space), ∀ t, C.p (f t) = a t := by
  let H : C(unitInterval × OpenInterval, PuncturedSphere) :=
    ⟨fun q ↦ ⟨a (contractParameter q.1 q.2), ha _
      (fun h ↦ (contractParameter_strict q.1 q.2).1.ne' (congrArg Subtype.val h))
      (fun h ↦ (contractParameter_strict q.1 q.2).2.ne (congrArg Subtype.val h))⟩, by
      apply Continuous.subtype_mk
      apply a.continuous.comp
      apply Continuous.subtype_mk
      fun_prop⟩
  obtain ⟨v, hv⟩ := C.surjective (a half)
  have hvn : C.p v ∉ MarkedSphere.marks := by
    rw [hv]
    exact ha half (by intro h; have := congrArg Subtype.val h; norm_num [half] at this)
      (by intro h; have := congrArg Subtype.val h; norm_num [half] at this)
  let f0 : C(OpenInterval, C.UnbranchedTotal) := ⟨fun _ ↦ ⟨v, hvn⟩, continuous_const⟩
  obtain ⟨F, hF, _⟩ := hL C OpenInterval H f0 (by
    intro s
    apply Subtype.ext
    simpa [H, contractParameter, half, f0, Cover.unbranchedProjection] using hv)
  let g : C(OpenInterval, GenusTwo.Space) :=
    ⟨fun s ↦ (F (1, s)).1, continuous_subtype_val.comp
      (F.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have hg : ∀ s : OpenInterval, C.p (g s) = a ⟨s.1, s.2.1.le, s.2.2.le⟩ := by
    intro s
    have h := congrArg Subtype.val (hF.2 1 s)
    simpa [g, H, contractParameter, Cover.unbranchedProjection] using h
  obtain ⟨w0, hw0, hu0⟩ := branch_fiber_unique C j
  obtain ⟨w1, hw1, hu1⟩ := branch_fiber_unique C k
  let f : unitInterval → GenusTwo.Space := fun t ↦
    if h : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1 then g ⟨t, h⟩
    else if t = 0 then w0 else w1
  have hp : ∀ t, C.p (f t) = a t := by
    intro t
    dsimp [f]
    split_ifs with hi hz
    · simpa using hg ⟨t, hi⟩
    · simpa only [hz, h0] using hw0
    · have ht1 : t = 1 := by
        apply Subtype.ext
        have ht0 : (t : ℝ) ≠ 0 := fun h ↦ hz (Subtype.ext h)
        have : (t : ℝ) = 1 := by
          simp only [mem_Ioo, not_and, not_lt] at hi
          exact le_antisymm t.2.2 (hi (lt_of_le_of_ne t.2.1 ht0.symm))
        exact this
      simpa only [ht1, h1] using hw1
  have hf : Continuous f := continuous_iff_continuousAt.mpr (by
    intro t
    by_cases hi : (t : ℝ) ∈ Set.Ioo (0 : ℝ) 1
    · let E : Set unitInterval := Subtype.val ⁻¹' Set.Ioo (0 : ℝ) 1
      have he : ContinuousOn f E := continuousOn_iff_continuous_domRestrict.mpr (by
        have hc : Continuous (fun s : E ↦ g ⟨s.1.1, s.2⟩) :=
          g.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
        apply hc.congr
        intro s
        dsimp [Set.domRestrict, f]
        rw [dite_eq_left (show (s.1 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 from s.2)])
      exact he.continuousAt ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds hi)
    · apply continuousAt_of_singleton_fiber C.isClosedMap
        ((a.continuous.congr (fun s ↦ (hp s).symm)).continuousAt)
      intro x hx
      by_cases ht0 : t = 0
      · have he : C.p (f t) = MarkedSphere.mark j := (hp t).trans (ht0 ▸ h0)
        have he0 : f t = w0 := hu0 _ he
        exact (hu0 x (hx.trans he)).trans he0.symm
      · have ht1 : t = 1 := by
          apply Subtype.ext
          have hn : (t : ℝ) ≠ 0 := fun h ↦ ht0 (Subtype.ext h)
          have hn0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 hn.symm
          have hn1 : ¬ (t : ℝ) < 1 := fun h ↦ hi ⟨hn0, h⟩
          exact le_antisymm t.2.2 (le_of_not_gt hn1)
        have he : C.p (f t) = MarkedSphere.mark k := (hp t).trans (ht1 ▸ h1)
        have he1 : f t = w1 := hu1 _ he
        exact (hu1 x (hx.trans he)).trans he1.symm)
  exact ⟨⟨f, hf⟩, hp⟩

end Topo.GenusTwoCoverInputs
