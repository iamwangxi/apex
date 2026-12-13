import Topo.ArcSurgerySideRectangle

/-! Positive-width physical transverse seams in one actual rectangle chart.
All cut disks, their intersection, and the complementary edge are supplied. -/

noncomputable section
open Set Topology

namespace Topo.MarkedSphere.ArcSurgeryTaskSide.RectSeam
open ClassicalInputs Topo.PLBigonSurgery

def bottom : Set Rectangle := Set.univ ×ˢ {0}
def offBottom : Set Rectangle := {p | p.2 ≠ 0}
def slab (s t : unitInterval) : Set Rectangle := Set.Icc s t ×ˢ Set.univ
def portion (f : C(Rectangle, Space)) (s t : unitInterval) : Set Space := f '' slab s t

def cutChart (f : C(Rectangle, Space)) (s t : unitInterval) : C(Rectangle, Space) :=
  ⟨fun p ↦ f (affI s t p.1, p.2),
    f.continuous.comp (((affI_continuous s t).comp continuous_fst).prodMk continuous_snd)⟩

theorem cutChart_injective {f : C(Rectangle, Space)} (hfi : Function.Injective f)
    {s t : unitInterval} (hst : s < t) : Function.Injective (cutChart f s t) := by
  intro p q he
  have he' := hfi he
  apply Prod.ext
  · exact affI_injective hst (congrArg Prod.fst he')
  · have h := congrArg (fun z : Rectangle ↦ z.2) he'
    exact h

theorem cutChart_range (f : C(Rectangle, Space)) {s t : unitInterval} (hst : s < t) :
    Set.range (cutChart f s t) = portion f s t := by
  apply Set.Subset.antisymm
  · rintro y ⟨p, rfl⟩
    exact ⟨(affI s t p.1, p.2), ⟨affI_mem_Icc hst.le p.1, Set.mem_univ _⟩, rfl⟩
  · rintro y ⟨⟨u, d⟩, ⟨hu, _⟩, rfl⟩
    obtain ⟨v, hv⟩ := affI_surj hst hu
    exact ⟨(v, d), by change f (affI s t v, d) = f (u, d); rw [hv]⟩

theorem portion_geometry (hJ : JordanSchoenflies) (f : C(Rectangle, Space))
    (hfi : Function.Injective f) {s t : unitInterval} (hst : s < t) :
    Nonempty (DiskPatch (portion f s t)) ∧
      interior (portion f s t) = cutChart f s t '' Rect.inside ∧
      frontier (portion f s t) = cutChart f s t '' Rect.boundary := by
  have h := Rect.diskPatch_of_embedding hJ (cutChart f s t) (cutChart_injective hfi hst)
  rwa [cutChart_range f hst] at h

def fiber (f : C(Rectangle, Space)) (c : unitInterval) : C(unitInterval, Space) :=
  ⟨fun d ↦ f (c, d), f.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem fiber_injective {f : C(Rectangle, Space)} (hfi : Function.Injective f)
    (c : unitInterval) : Function.Injective (fiber f c) := by
  intro d e he
  exact congrArg Prod.snd (hfi he)

theorem fiber_range (f : C(Rectangle, Space)) (c : unitInterval) :
    Set.range (fiber f c) = f '' ({c} ×ˢ Set.univ) := by
  apply Set.Subset.antisymm
  · rintro y ⟨d, hd⟩
    exact ⟨(c, d), ⟨Set.mem_singleton c, Set.mem_univ d⟩, hd⟩
  · rintro y ⟨⟨u, d⟩, ⟨hu, _⟩, hd⟩
    obtain rfl := Set.mem_singleton_iff.mp hu
    exact ⟨d, hd⟩

theorem fiber_left_frontier (hJ : JordanSchoenflies) (f : C(Rectangle, Space))
    (hfi : Function.Injective f) {s t : unitInterval} (hst : s < t) :
    Set.range (fiber f s) ⊆ frontier (portion f s t) := by
  rintro y ⟨d, rfl⟩
  rw [(portion_geometry hJ f hfi hst).2.2]
  refine ⟨(0, d), ?_, ?_⟩
  · rw [Rect.boundary_eq]
    exact Or.inr ((Rect.mem_upper (0, d)).mpr (Or.inl rfl))
  · change f (affI s t 0, d) = f (s, d)
    rw [affI_zero]

theorem fiber_right_frontier (hJ : JordanSchoenflies) (f : C(Rectangle, Space))
    (hfi : Function.Injective f) {s t : unitInterval} (hst : s < t) :
    Set.range (fiber f t) ⊆ frontier (portion f s t) := by
  rintro y ⟨d, rfl⟩
  rw [(portion_geometry hJ f hfi hst).2.2]
  refine ⟨(1, d), ?_, ?_⟩
  · rw [Rect.boundary_eq]
    exact Or.inl ((Rect.mem_lower (1, d)).mpr (Or.inr rfl))
  · change f (affI s t 1, d) = f (t, d)
    rw [affI_one]

theorem portions_inter {f : C(Rectangle, Space)} (hfi : Function.Injective f)
    {s c t : unitInterval} (hsc : s ≤ c) (hct : c ≤ t) :
    portion f s c ∩ portion f c t = Set.range (fiber f c) := by
  rw [portion, portion, ← Set.image_inter hfi, fiber_range]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨hl, _⟩, ⟨hr, _⟩⟩
    exact ⟨Set.mem_singleton_iff.mpr (le_antisymm hl.2 hr.1), Set.mem_univ _⟩
  · rintro ⟨hp, _⟩
    obtain he := Set.mem_singleton_iff.mp hp
    constructor
    · refine ⟨?_, Set.mem_univ _⟩
      change s ≤ p.1 ∧ p.1 ≤ c
      rw [he]
      exact ⟨hsc, le_rfl⟩
    · refine ⟨?_, Set.mem_univ _⟩
      change c ≤ p.1 ∧ p.1 ≤ t
      rw [he]
      exact ⟨le_rfl, hct⟩

theorem portions_union (f : C(Rectangle, Space)) {s c t : unitInterval}
    (hsc : s ≤ c) (hct : c ≤ t) : portion f s c ∪ portion f c t = portion f s t := by
  rw [portion, portion, ← Set.image_union, portion]
  congr 1
  ext p
  constructor
  · rintro (⟨hl, _⟩ | ⟨hr, _⟩)
    · exact ⟨⟨hl.1, hl.2.trans hct⟩, Set.mem_univ _⟩
    · exact ⟨⟨hsc.trans hr.1, hr.2⟩, Set.mem_univ _⟩
  · rintro ⟨hp, _⟩
    by_cases hc : p.1 ≤ c
    · exact Or.inl ⟨⟨hp.1, hc⟩, Set.mem_univ _⟩
    · exact Or.inr ⟨⟨(not_le.mp hc).le, hp.2⟩, Set.mem_univ _⟩

theorem raw_on_frontier (hJ : JordanSchoenflies) (f : C(Rectangle, Space))
    (hfi : Function.Injective f) {R : Set Space}
    (hR : R ∩ Set.range f ⊆ f '' bottom) {s t : unitInterval} (hst : s < t) :
    R ∩ portion f s t ⊆ frontier (portion f s t) := by
  obtain ⟨P⟩ := (portion_geometry hJ f hfi hst).1
  rintro y ⟨hyR, hyP⟩
  rw [P.closed.frontier_eq]
  refine ⟨hyP, ?_⟩
  rw [(portion_geometry hJ f hfi hst).2.1]
  rintro ⟨p, hp, rfl⟩
  have hmap : cutChart f s t p ∈ Set.range f := ⟨(affI s t p.1, p.2), rfl⟩
  obtain ⟨q, hq, hqe⟩ := hR ⟨hyR, hmap⟩
  have he : q = (affI s t p.1, p.2) := hfi hqe
  have hq0 : q.2 = 0 := hq.2
  have hp0 : p.2 = 0 := (congrArg Prod.snd he).symm.trans hq0
  exact hp.2.1.ne' hp0

theorem avoids_interior (hJ : JordanSchoenflies) (f : C(Rectangle, Space))
    (hfi : Function.Injective f) {A : Set Space} (hA : Disjoint A (f '' offBottom))
    {s t : unitInterval} (hst : s < t) : Disjoint A (interior (portion f s t)) := by
  rw [(portion_geometry hJ f hfi hst).2.1]
  apply Set.disjoint_left.mpr
  rintro y hyA ⟨p, hp, rfl⟩
  exact Set.disjoint_left.mp hA hyA
    ⟨(affI s t p.1, p.2), hp.2.1.ne', rfl⟩

/-- The transverse seam and all geometric fields consumed by gluing are
actual constructions in the common rectangle chart. -/
theorem exists_seamed_split (hJ : JordanSchoenflies) (f : C(Rectangle, Space))
    (hfi : Function.Injective f) {R A : Set Space}
    (hR : R ∩ Set.range f ⊆ f '' bottom) (hA : Disjoint A (f '' offBottom))
    {s c t : unitInterval} (hsc : s < c) (hct : c < t) :
    ∃ _P₁ : DiskPatch (portion f s c), ∃ _P₂ : DiskPatch (portion f c t),
      ∃ o : C(unitInterval, Space),
        Function.Injective (fiber f c) ∧ Function.Injective o ∧
        o 0 = fiber f c 0 ∧ o 1 = fiber f c 1 ∧
        Set.range (fiber f c) ∩ Set.range o = {fiber f c 0, fiber f c 1} ∧
        Set.range (fiber f c) ⊆ frontier (portion f s c) ∧
        frontier (portion f c t) = Set.range (fiber f c) ∪ Set.range o ∧
        portion f s c ∩ portion f c t = Set.range (fiber f c) ∧
        R ∩ Set.range (fiber f c) ⊆ {fiber f c 0, fiber f c 1} ∧
        Disjoint A (Set.range (fiber f c) \ {fiber f c 0, fiber f c 1}) ∧
        Nonempty (DiskPatch (portion f s t)) ∧
        R ∩ portion f s t ⊆ frontier (portion f s t) ∧ Disjoint A (interior (portion f s t)) := by
  obtain ⟨P₁⟩ := (portion_geometry hJ f hfi hsc).1
  obtain ⟨P₂⟩ := (portion_geometry hJ f hfi hct).1
  have hℓ := fiber_injective hfi c
  have hl := fiber_right_frontier hJ f hfi hsc
  have hr := fiber_left_frontier hJ f hfi hct
  obtain ⟨o, ho, ho0, ho1, hmeet, hfront⟩ := exists_complementary_arc P₂ hℓ hr
  have hRℓ : R ∩ Set.range (fiber f c) ⊆ {fiber f c 0, fiber f c 1} := by
    rintro y ⟨hyR, d, hd⟩
    obtain ⟨q, hq, hqy⟩ := hR ⟨hyR, ⟨(c, d), hd⟩⟩
    have he : q = (c, d) := hfi (hqy.trans hd.symm)
    have hd0 : d = 0 := (congrArg Prod.snd he).symm.trans (show q.2 = 0 from hq.2)
    exact Or.inl (hd.symm.trans (by change f (c, d) = f (c, 0); rw [hd0]))
  have hAℓ : Disjoint A (Set.range (fiber f c) \ {fiber f c 0, fiber f c 1}) := by
    apply Set.disjoint_left.mpr
    rintro y hyA ⟨⟨d, hd⟩, hn⟩
    have hd0 : d ≠ 0 := by
      intro he
      exact hn (Or.inl (hd.symm.trans (by change f (c, d) = f (c, 0); rw [he])))
    exact Set.disjoint_left.mp hA hyA ⟨(c, d), hd0, hd⟩
  obtain ⟨hP, hraw, hfree⟩ := Seams.glue_sides hJ P₁ P₂ hℓ ho ho0.symm ho1.symm
    hmeet hfront hl (portions_inter hfi hsc.le hct.le)
      (raw_on_frontier hJ f hfi hR hsc) (raw_on_frontier hJ f hfi hR hct) hRℓ
      (avoids_interior hJ f hfi hA hsc) (avoids_interior hJ f hfi hA hct) hAℓ
  rw [portions_union f hsc.le hct.le] at hP hraw hfree
  exact ⟨P₁, P₂, o, hℓ, ho, ho0, ho1, hmeet, hl, hfront,
    portions_inter hfi hsc.le hct.le, hRℓ, hAℓ, hP, hraw, hfree⟩

end Topo.MarkedSphere.ArcSurgeryTaskSide.RectSeam
