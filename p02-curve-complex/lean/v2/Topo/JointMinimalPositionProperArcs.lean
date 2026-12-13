import Topo.FiniteSurgeryChainSphere
import Topo.BasedLoopIsotopySplit

/-! Compactified proper arcs and their relation to the marked-sphere model.
The endpoints may coincide. Interior parameters always avoid all six marks. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.JointMinimalPosition
open ClassicalInputs

abbrev PuncturedSphere := {x : Space // x ∉ marks}
abbrev OpenParameter := {s : unitInterval // s ≠ 0 ∧ s ≠ 1}

/-- A simple proper arc in the end compactification of the punctured sphere.
Only the two endpoint parameters are allowed to have the same image. -/
structure ProperArc where
  first : Mark
  last : Mark
  param : C(unitInterval, Space)
  start : param 0 = mark first
  finish : param 1 = mark last
  avoids : ∀ s, s ≠ 0 → s ≠ 1 → param s ∉ marks
  simple : ∀ s t, param s = param t →
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)

def ProperArc.carrier (a : ProperArc) : Set Space := Set.range a.param

def ProperArc.punctured (a : ProperArc) : C(OpenParameter, PuncturedSphere) :=
  ⟨fun s ↦ ⟨a.param s.1, a.avoids s.1 s.2.1 s.2.2⟩,
    (a.param.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem ProperArc.punctured_injective (a : ProperArc) :
    Function.Injective a.punctured := by
  intro s t h
  rcases a.simple s.1 t.1 (congrArg Subtype.val h) with he | he | he
  · exact Subtype.ext he
  · exact False.elim (s.2.1 he.1)
  · exact False.elim (s.2.2 he.1)

/-- Removing the endpoints is literally removing all the marked points from
the filled carrier, including for two ends at the same puncture. -/
theorem ProperArc.punctured_image (a : ProperArc) :
    Set.range (fun s : OpenParameter ↦ (a.punctured s).1) = a.carrier \ marks := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨Set.mem_range_self s.1, a.avoids s.1 s.2.1 s.2.2⟩
  · rintro ⟨⟨s, rfl⟩, hs⟩
    have hs0 : s ≠ 0 := by
      intro h
      subst s
      exact hs (a.start ▸ Set.mem_range_self a.first)
    have hs1 : s ≠ 1 := by
      intro h
      subst s
      exact hs (a.finish ▸ Set.mem_range_self a.last)
    exact ⟨⟨s, hs0, hs1⟩, rfl⟩

def ProperArc.ofSegment {Z : Set Space} (w : SegmentWitness Z) : ProperArc where
  first := w.first
  last := w.last
  param := ⟨w.param, w.continuous⟩
  start := w.start
  finish := w.finish
  avoids := w.avoids
  simple _s _t h := Or.inl (w.injective h)

@[simp] theorem ProperArc.ofSegment_carrier {Z : Set Space} (w : SegmentWitness Z) :
    (ProperArc.ofSegment w).carrier = Z := w.image

def ProperArc.ofCircle {Z : Set Space} (w : CircleWitness Z) : ProperArc where
  first := w.base
  last := w.base
  param := ⟨w.param ∘ circleCut, w.continuous.comp circleCut_continuous⟩
  start := by simp [w.based]
  finish := by simp [w.based]
  avoids s hs0 hs1 := w.avoids _ (fun h ↦ by
    rcases (circleCut_eq_one s).mp h with h | h
    · exact hs0 h
    · exact hs1 h)
  simple s t h := by
    have he := w.injective h
    by_cases hs : s = 1
    · subst s
      have ht : t = 0 ∨ t = 1 := (circleCut_eq_one t).mp (by simpa using he.symm)
      rcases ht with rfl | rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl rfl
    by_cases ht : t = 1
    · subst t
      have hs0 : s = 0 := ((circleCut_eq_one s).mp (by simpa using he)).resolve_right hs
      exact Or.inr (Or.inl ⟨hs0, rfl⟩)
    exact Or.inl (by
      have h' := congrArg circleSection he
      simpa only [circleSection_cut hs, circleSection_cut ht] using h')

@[simp] theorem ProperArc.ofCircle_carrier {Z : Set Space} (w : CircleWitness Z) :
    (ProperArc.ofCircle w).carrier = Z := by
  change Set.range (w.param ∘ circleCut) = Z
  rw [Set.range_comp, (show Function.Surjective circleCut from
    fun z ↦ ⟨circleSection z, circleCut_section z⟩).range_eq, Set.image_univ, w.image]

def ProperArc.segment (a : ProperArc) (hne : a.first ≠ a.last) :
    SegmentWitness a.carrier where
  first := a.first
  last := a.last
  distinct := hne
  param := a.param
  continuous := a.param.continuous
  injective := by
    intro s t h
    rcases a.simple s t h with he | he | he
    · exact he
    · have hm : mark a.first = mark a.last := by simpa [he.1, he.2, a.start, a.finish] using h
      exact False.elim (hne (mark_injective hm))
    · have hm : mark a.last = mark a.first := by simpa [he.1, he.2, a.start, a.finish] using h
      exact False.elim (hne (mark_injective hm.symm))
  image := rfl
  start := a.start
  finish := a.finish
  avoids := a.avoids

def ProperArc.circleParam (a : ProperArc) : Circle → Space :=
  fun z ↦ a.param (circleSection z)

theorem ProperArc.circleParam_cut (a : ProperArc) (he : a.first = a.last)
    (s : unitInterval) : a.circleParam (circleCut s) = a.param s := by
  by_cases hs : s = 1
  · subst s
    simp [ProperArc.circleParam, a.start, a.finish, he]
  · simp only [ProperArc.circleParam, circleSection_cut hs]

/-- Fill the two equal ends by a single point. Continuity is proved through
the compact interval quotient; the discontinuous section is never assumed
continuous at the filled point. -/
theorem ProperArc.circleParam_continuous (a : ProperArc) (he : a.first = a.last) :
    Continuous a.circleParam := by
  have hsurj : Function.Surjective circleCut := fun z ↦ ⟨circleSection z, circleCut_section z⟩
  have hquot := circleCut_continuous.isClosedMap.isQuotientMap circleCut_continuous hsurj
  apply hquot.continuous_iff.mpr
  have hf : a.circleParam ∘ circleCut = a.param := by
    funext s
    exact a.circleParam_cut he s
  rw [hf]
  exact a.param.continuous

def ProperArc.circle (a : ProperArc) (he : a.first = a.last) :
    CircleWitness a.carrier where
  base := a.first
  param := a.circleParam
  continuous := a.circleParam_continuous he
  injective := by
    intro z w h
    rcases a.simple (circleSection z) (circleSection w) h with hs | hs | hs
    · simpa only [circleCut_section] using congrArg circleCut hs
    · exact False.elim ((ne_of_lt (circleSection_lt_one w)) hs.2)
    · exact False.elim ((ne_of_lt (circleSection_lt_one z)) hs.1)
  image := by
    apply Set.Subset.antisymm
    · rintro x ⟨z, rfl⟩
      exact Set.mem_range_self (circleSection z)
    · rintro x ⟨s, rfl⟩
      exact ⟨circleCut s, a.circleParam_cut he s⟩
  based := by simp [ProperArc.circleParam, a.start]
  avoids z hz := a.avoids _ (ne_of_gt (circleSection_pos hz))
    (ne_of_lt (circleSection_lt_one z))

def ProperArc.toArc (a : ProperArc) : Arc :=
  ⟨a.carrier, by
    by_cases he : a.first = a.last
    · exact Or.inr ⟨a.circle he⟩
    · exact Or.inl ⟨a.segment he⟩⟩

@[simp] theorem ProperArc.toArc_carrier (a : ProperArc) : a.toArc.1 = a.carrier := rfl

theorem exists_proper_of_arc (a : Arc) : ∃ p : ProperArc, p.carrier = a.1 := by
  rcases a.2 with hs | hs
  · obtain ⟨w⟩ := hs
    exact ⟨ProperArc.ofSegment w, w.image⟩
  · obtain ⟨w⟩ := hs
    exact ⟨ProperArc.ofCircle w, ProperArc.ofCircle_carrier w⟩

/-- Proper homotopy on the filled compactification: no intermediate interior
parameter can hit any puncture. The endpoint labels are fixed individually. -/
structure ProperHomotopy (a b : ProperArc) where
  first_eq : a.first = b.first
  last_eq : a.last = b.last
  map : C(unitInterval × unitInterval, Space)
  source : ∀ s, map (s, 0) = a.param s
  target : ∀ s, map (s, 1) = b.param s
  start : ∀ t, map (0, t) = mark a.first
  finish : ∀ t, map (1, t) = mark a.last
  avoids : ∀ s t, s ≠ 0 → s ≠ 1 → map (s, t) ∉ marks

def ProperlyHomotopic (Z Z' : Set Space) : Prop :=
  ∃ a b : ProperArc, a.carrier = Z ∧ b.carrier = Z' ∧ Nonempty (ProperHomotopy a b)

def ProperHomotopy.punctured {a b : ProperArc} (H : ProperHomotopy a b) :
    C(OpenParameter × unitInterval, PuncturedSphere) :=
  ⟨fun st ↦ ⟨H.map (st.1.1, st.2), H.avoids _ _ st.1.2.1 st.1.2.2⟩,
    (H.map.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _⟩

def ProperArc.map (a : ProperArc) (h : FixedHomeomorph) : ProperArc where
  first := a.first
  last := a.last
  param := ⟨h.1 ∘ a.param, h.1.continuous.comp a.param.continuous⟩
  start := by simp [a.start, h.2]
  finish := by simp [a.finish, h.2]
  avoids s hs0 hs1 hm := a.avoids s hs0 hs1 ((h.mem_marks _).mp hm)
  simple s t he := a.simple s t (h.1.injective he)

@[simp] theorem ProperArc.map_carrier (a : ProperArc) (h : FixedHomeomorph) :
    (a.map h).carrier = h.1 '' a.carrier := Set.range_comp h.1 a.param

def ProperArc.isotopyHomotopy (a : ProperArc) (H : AmbientIsotopy marks) :
    ProperHomotopy a (a.map (isotopySlice H 1)) where
  first_eq := rfl
  last_eq := rfl
  map := ⟨fun st ↦ H.slice st.2 (a.param st.1),
    H.continuous.comp ((a.param.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  source s := H.at_zero _
  target s := rfl
  start t := by simp [a.start, H.fixed t _ (Set.mem_range_self a.first)]
  finish t := by simp [a.finish, H.fixed t _ (Set.mem_range_self a.last)]
  avoids s t hs0 hs1 hm := a.avoids s hs0 hs1 ((isotopySlice H t).mem_marks _ |>.mp hm)

theorem properlyHomotopic_of_ambient {a b : Arc}
    (hi : AmbientIsotopic marks a.1 b.1) : ProperlyHomotopic a.1 b.1 := by
  obtain ⟨p, hp⟩ := exists_proper_of_arc a
  obtain ⟨H, hH⟩ := hi
  exact ⟨p, p.map (isotopySlice H 1), hp,
    by rw [ProperArc.map_carrier, hp]; exact hH, ⟨p.isotopyHomotopy H⟩⟩

def ProperHomotopy.circleMap {a b : ProperArc} (H : ProperHomotopy a b) :
    Circle × unitInterval → Space := fun zt ↦ H.map (circleSection zt.1, zt.2)

theorem ProperHomotopy.circleMap_cut {a b : ProperArc} (H : ProperHomotopy a b)
    (he : a.first = a.last) (s t : unitInterval) :
    H.circleMap (circleCut s, t) = H.map (s, t) := by
  by_cases hs : s = 1
  · subst s
    simp [ProperHomotopy.circleMap, H.start, H.finish, he]
  · simp only [ProperHomotopy.circleMap, circleSection_cut hs]

theorem ProperHomotopy.circleMap_continuous {a b : ProperArc}
    (H : ProperHomotopy a b) (he : a.first = a.last) : Continuous H.circleMap := by
  let q : unitInterval × unitInterval → Circle × unitInterval := fun st ↦ (circleCut st.1, st.2)
  have hc : Continuous q := (circleCut_continuous.comp continuous_fst).prodMk continuous_snd
  have hsurj : Function.Surjective q := fun zt ↦
    ⟨(circleSection zt.1, zt.2), Prod.ext (circleCut_section _) rfl⟩
  have hquot := hc.isClosedMap.isQuotientMap hc hsurj
  apply hquot.continuous_iff.mpr
  have hf : H.circleMap ∘ q = H.map := by
    funext st
    exact H.circleMap_cut he st.1 st.2
  rw [hf]
  exact H.map.continuous

theorem ProperHomotopy.toBasedCircle {a b : ProperArc} (H : ProperHomotopy a b)
    (he : a.first = a.last) :
    BasedCircleHomotopy (a.circle he)
      (b.circle (H.first_eq.symm.trans (he.trans H.last_eq))) Set.univ := by
  refine ⟨⟨H.circleMap, H.circleMap_continuous he⟩, ?_, ?_, ?_,
    fun _ _ ↦ Set.mem_univ _, ?_⟩
  · exact fun z ↦ H.source (circleSection z)
  · exact fun z ↦ H.target (circleSection z)
  · intro t
    simp [ProperHomotopy.circleMap, ProperArc.circle, ProperArc.circleParam, H.start, a.start]
  · intro z t hm
    by_cases hz : z = 1
    · subst z
      exact hm.2 (by simp [ProperHomotopy.circleMap, H.start, ProperArc.circle])
    · exact H.avoids _ _ (ne_of_gt (circleSection_pos hz))
        (ne_of_lt (circleSection_lt_one z)) hm.1

/-- The textbook proper class coincides with the existing ambient-isotopy
class. The loop case uses the already-audited nonzero part of C4ls. -/
theorem ambient_of_properlyHomotopic (ci : InteriorEndpointIsotopy)
    (cl : BasedLoopIsotopySplit) {Z Z' : Set Space} (heZ : Essential Z)
    (h : ProperlyHomotopic Z Z') : AmbientIsotopic marks Z Z' := by
  obtain ⟨a, b, ha, hb, ⟨H⟩⟩ := h
  subst Z
  subst Z'
  by_cases he : a.first = a.last
  · exact cl.isotopic_of_essential (a.circle he)
      (b.circle (H.first_eq.symm.trans (he.trans H.last_eq))) H.first_eq heZ
      (H.toBasedCircle he)
  · have he' : b.first ≠ b.last := by
      intro hb
      exact he (H.first_eq.trans (hb.trans H.last_eq.symm))
    apply ci _ _ (a.segment he) (b.segment he') H.first_eq H.last_eq
    exact ⟨H.map, H.source, H.target,
      fun t ↦ (H.start t).trans a.start.symm,
      fun t ↦ (H.finish t).trans a.finish.symm, fun _ _ ↦ Set.mem_univ _, H.avoids⟩

theorem properlyHomotopic_iff_ambient (ci : InteriorEndpointIsotopy)
    (cl : BasedLoopIsotopySplit) (a : EssentialArc) (b : Arc) :
    ProperlyHomotopic a.1.1 b.1 ↔ AmbientIsotopic marks a.1.1 b.1 :=
  ⟨ambient_of_properlyHomotopic ci cl a.2, properlyHomotopic_of_ambient⟩

end Topo.MarkedSphere.JointMinimalPosition
