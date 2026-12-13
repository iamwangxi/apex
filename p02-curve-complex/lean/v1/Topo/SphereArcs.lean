import Topo.MarkedSphere

/-! Unoriented embedded intervals and based embedded circles on the marked sphere. -/

noncomputable section
open Set Topology Classical

namespace Topo.MarkedSphere

/-- A non-loop has an injective parametrization on the *whole* closed interval. -/
structure SegmentWitness (Z : Set Space) where
  first : Mark
  last : Mark
  distinct : first ≠ last
  param : unitInterval → Space
  continuous : Continuous param
  injective : Function.Injective param
  image : Set.range param = Z
  start : param 0 = mark first
  finish : param 1 = mark last
  avoids : ∀ t, t ≠ 0 → t ≠ 1 → param t ∉ marks

/-- A loop is an embedded circle, based at `1`, and meets precisely one mark. -/
structure CircleWitness (Z : Set Space) where
  base : Mark
  param : Circle → Space
  continuous : Continuous param
  injective : Function.Injective param
  image : Set.range param = Z
  based : param 1 = mark base
  avoids : ∀ z, z ≠ 1 → param z ∉ marks

def IsArc (Z : Set Space) : Prop :=
  Nonempty (SegmentWitness Z) ∨ Nonempty (CircleWitness Z)

/-- Equality is equality of subsets; neither orientations nor parametrizations survive. -/
abbrev Arc := {Z : Set Space // IsArc Z}

def endpoints (Z : Set Space) : Finset Mark := Finset.univ.filter (fun i ↦ mark i ∈ Z)
def Arc.ends (a : Arc) : Finset Mark := endpoints a.1
def Arc.Loop (a : Arc) : Prop := a.ends.card = 1
def Arc.interior (a : Arc) : Set Space := a.1 \ marks

@[simp] theorem mem_endpoints (Z : Set Space) (i : Mark) :
    i ∈ endpoints Z ↔ mark i ∈ Z := by simp [endpoints]

theorem SegmentWitness.isClosedEmbedding {Z : Set Space} (w : SegmentWitness Z) :
    IsClosedEmbedding w.param := w.continuous.isClosedEmbedding w.injective

theorem CircleWitness.isClosedEmbedding {Z : Set Space} (w : CircleWitness Z) :
    IsClosedEmbedding w.param := w.continuous.isClosedEmbedding w.injective

theorem SegmentWitness.endpoints {Z : Set Space} (w : SegmentWitness Z) :
    endpoints Z = {w.first, w.last} := by
  ext k
  simp only [mem_endpoints, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hk
    rw [← w.image] at hk
    obtain ⟨t, ht⟩ := hk
    by_cases h0 : t = 0
    · subst t
      exact Or.inl (mark_injective (ht.symm.trans w.start))
    by_cases h1 : t = 1
    · subst t
      exact Or.inr (mark_injective (ht.symm.trans w.finish))
    exact False.elim (w.avoids t h0 h1 ⟨k, ht.symm⟩)
  · rintro (rfl | rfl)
    · simpa only [w.image] using
        (show mark w.first ∈ Set.range w.param from ⟨0, w.start⟩)
    · simpa only [w.image] using
        (show mark w.last ∈ Set.range w.param from ⟨1, w.finish⟩)

theorem CircleWitness.endpoints {Z : Set Space} (w : CircleWitness Z) :
    endpoints Z = {w.base} := by
  ext k
  simp only [mem_endpoints, Finset.mem_singleton]
  constructor
  · intro hk
    rw [← w.image] at hk
    obtain ⟨z, hz⟩ := hk
    by_cases h1 : z = 1
    · subst z
      exact mark_injective (hz.symm.trans w.based)
    exact False.elim (w.avoids z h1 ⟨k, hz.symm⟩)
  · rintro rfl
    simpa only [w.image] using
      (show mark w.base ∈ Set.range w.param from ⟨1, w.based⟩)

theorem Arc.loop_iff_circle (a : Arc) : a.Loop ↔ Nonempty (CircleWitness a.1) := by
  constructor
  · intro h
    rcases a.2 with hs | hw
    · obtain ⟨w⟩ := hs
      have he := w.endpoints
      have hc : a.ends.card = 2 := by
        change (endpoints a.1).card = 2
        rw [he, Finset.card_pair w.distinct]
      exact False.elim (by unfold Arc.Loop at h; omega)
    · exact hw
  · rintro ⟨w⟩
    change (endpoints a.1).card = 1
    rw [w.endpoints]
    simp

theorem Arc.nonloop_iff_segment (a : Arc) : ¬ a.Loop ↔ Nonempty (SegmentWitness a.1) := by
  constructor
  · intro h
    exact a.2.resolve_right (mt a.loop_iff_circle.mpr h)
  · rintro ⟨w⟩ h
    have hc : a.ends.card = 2 := by
      change (endpoints a.1).card = 2
      rw [w.endpoints, Finset.card_pair w.distinct]
    unfold Arc.Loop at h
    omega

theorem Arc.ends_card (a : Arc) : a.ends.card = 1 ∨ a.ends.card = 2 := by
  rcases a.2 with hs | hc
  · obtain ⟨w⟩ := hs
    right
    change (endpoints a.1).card = 2
    rw [w.endpoints, Finset.card_pair w.distinct]
  · obtain ⟨w⟩ := hc
    left
    change (endpoints a.1).card = 1
    rw [w.endpoints]
    simp

/-- Homeomorphisms fixing the six labelled points; no chart or local model involved. -/
abbrev FixedHomeomorph := {h : Space ≃ₜ Space // ∀ i, h (mark i) = mark i}

def FixedHomeomorph.symm (h : FixedHomeomorph) : FixedHomeomorph :=
  ⟨h.1.symm, fun i ↦ h.1.injective (by rw [Homeomorph.apply_symm_apply, h.2])⟩

theorem FixedHomeomorph.mem_marks (h : FixedHomeomorph) (x : Space) :
    h.1 x ∈ marks ↔ x ∈ marks := by
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, h.1.injective ((h.2 i).trans hi)⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, (h.2 i).symm⟩

theorem FixedHomeomorph.endpoints (h : FixedHomeomorph) (Z : Set Space) :
    endpoints (h.1 '' Z) = endpoints Z := by
  ext i
  simp only [mem_endpoints]
  constructor
  · rintro ⟨x, hx, he⟩
    have hx' : x = mark i := h.1.injective (he.trans (h.2 i).symm)
    exact hx' ▸ hx
  · intro hi
    exact ⟨mark i, hi, h.2 i⟩

def SegmentWitness.map {Z : Set Space} (w : SegmentWitness Z) (h : FixedHomeomorph) :
    SegmentWitness (h.1 '' Z) where
  first := w.first
  last := w.last
  distinct := w.distinct
  param := h.1 ∘ w.param
  continuous := h.1.continuous.comp w.continuous
  injective := h.1.injective.comp w.injective
  image := by rw [Set.range_comp, w.image]
  start := by simp [w.start, h.2]
  finish := by simp [w.finish, h.2]
  avoids t h0 h1 hm := w.avoids t h0 h1 ((h.mem_marks _).mp hm)

def CircleWitness.map {Z : Set Space} (w : CircleWitness Z) (h : FixedHomeomorph) :
    CircleWitness (h.1 '' Z) where
  base := w.base
  param := h.1 ∘ w.param
  continuous := h.1.continuous.comp w.continuous
  injective := h.1.injective.comp w.injective
  image := by rw [Set.range_comp, w.image]
  based := by simp [w.based, h.2]
  avoids z hz hm := w.avoids z hz ((h.mem_marks _).mp hm)

def Arc.map (a : Arc) (h : FixedHomeomorph) : Arc := ⟨h.1 '' a.1, by
  rcases a.2 with hs | hc
  · exact Or.inl (hs.map (fun w ↦ w.map h))
  · exact Or.inr (hc.map (fun w ↦ w.map h))⟩

theorem Arc.map_ends (a : Arc) (h : FixedHomeomorph) : (a.map h).ends = a.ends :=
  h.endpoints a.1

theorem Arc.map_loop (a : Arc) (h : FixedHomeomorph) : (a.map h).Loop ↔ a.Loop := by
  unfold Arc.Loop
  rw [a.map_ends]

def isotopySlice (H : AmbientIsotopy marks) (t : unitInterval) : FixedHomeomorph :=
  ⟨H.slice t, fun i ↦ H.fixed t (mark i) ⟨i, rfl⟩⟩

theorem isotopic_endpoints {Z Z' : Set Space} (h : AmbientIsotopic marks Z Z') :
    endpoints Z = endpoints Z' := by
  obtain ⟨H, rfl⟩ := h
  exact ((isotopySlice H 1).endpoints Z).symm

theorem isotopic_loop {a b : Arc} (h : AmbientIsotopic marks a.1 b.1) :
    a.Loop ↔ b.Loop := by
  change (endpoints a.1).card = 1 ↔ (endpoints b.1).card = 1
  rw [isotopic_endpoints h]

end Topo.MarkedSphere
