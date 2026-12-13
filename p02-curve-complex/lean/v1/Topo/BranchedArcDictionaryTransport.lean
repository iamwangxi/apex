import Topo.BranchPointIsotopyExtension
import Topo.BranchedArcLiftContinuedResults

/-! Transport by homeomorphisms which may permute the six marks.
No curve dictionary or symmetric representative theorem is assumed here. -/
noncomputable section
open Set Topology

namespace Topo.MarkedSphere

/-- A homeomorphism preserving the set of marks, with no prescribed labels. -/
abbrev MarkHomeomorph := {g : Space ≃ₜ Space // g '' marks = marks}

namespace MarkHomeomorph

theorem mem_marks (g : MarkHomeomorph) (x : Space) :
    g.1 x ∈ marks ↔ x ∈ marks := by
  constructor
  · intro hx
    have hi : g.1 x ∈ g.1 '' marks := g.2.symm ▸ hx
    obtain ⟨y, hy, he⟩ := hi
    exact g.1.injective he ▸ hy
  · intro hx
    exact Eq.mp (congrArg (fun S : Set Space ↦ g.1 x ∈ S) g.2)
      (Set.mem_image_of_mem g.1 hx)

def markIndex (g : MarkHomeomorph) (i : Mark) : Mark :=
  Classical.choose ((g.mem_marks (mark i)).mpr ⟨i, rfl⟩)

@[simp] theorem markIndex_eq (g : MarkHomeomorph) (i : Mark) :
    mark (g.markIndex i) = g.1 (mark i) :=
  Classical.choose_spec ((g.mem_marks (mark i)).mpr ⟨i, rfl⟩)

theorem markIndex_injective (g : MarkHomeomorph) : Function.Injective g.markIndex := by
  intro i j hij
  apply mark_injective
  apply g.1.injective
  rw [← g.markIndex_eq i, ← g.markIndex_eq j, hij]

end MarkHomeomorph

def SegmentWitness.mapMarks {Z : Set Space} (w : SegmentWitness Z)
    (g : MarkHomeomorph) : SegmentWitness (g.1 '' Z) where
  first := g.markIndex w.first
  last := g.markIndex w.last
  distinct := fun h ↦ w.distinct (g.markIndex_injective h)
  param := g.1 ∘ w.param
  continuous := g.1.continuous.comp w.continuous
  injective := g.1.injective.comp w.injective
  image := by rw [Set.range_comp, w.image]
  start := by simpa only [Function.comp_apply, w.start] using (g.markIndex_eq w.first).symm
  finish := by simpa only [Function.comp_apply, w.finish] using (g.markIndex_eq w.last).symm
  avoids t h0 h1 hm := w.avoids t h0 h1 ((g.mem_marks _).mp hm)

/-- The image is the actual subset image, including its endpoints. -/
def Arc.mapNonloop (a : Arc) (hn : ¬ a.Loop) (g : MarkHomeomorph) : Arc :=
  ⟨g.1 '' a.1, Or.inl ((a.nonloop_iff_segment.mp hn).map (fun w ↦ w.mapMarks g))⟩

@[simp] theorem Arc.mapNonloop_carrier (a : Arc) (hn : ¬ a.Loop)
    (g : MarkHomeomorph) : (a.mapNonloop hn g).1 = g.1 '' a.1 := rfl

theorem Arc.mapNonloop_nonloop (a : Arc) (hn : ¬ a.Loop) (g : MarkHomeomorph) :
    ¬ (a.mapNonloop hn g).Loop :=
  (a.mapNonloop hn g).nonloop_iff_segment.mpr
    ((a.nonloop_iff_segment.mp hn).map (fun w ↦ w.mapMarks g))

/-- The already frozen arc-complement input supplies downstairs essentiality. -/
theorem nonloop_essential_of_arcComplement
    (hA : GenusTwoSphereClassical.ArcComplement) (a : Arc) (hn : ¬ a.Loop) :
    Essential a.1 := by
  obtain ⟨w⟩ := a.nonloop_iff_segment.mp hn
  apply essential_of_nonseparating
  rw [← w.image]
  exact (hA ⟨w.param, w.continuous⟩ w.injective).isPreconnected

end Topo.MarkedSphere

namespace Topo.GenusTwoCoverInputs
open GenusTwo SurfaceCurves

/-- Exact transport of a full preimage by a homeomorphism covering `g`. -/
theorem image_preimage_of_over (C : Cover) (f : Space ≃ₜ Space) (g : Sphere ≃ₜ Sphere)
    (hover : ∀ x, C.p (f x) = g (C.p x)) (Z : Set Sphere) :
    f '' (C.p ⁻¹' Z) = C.p ⁻¹' (g '' Z) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨C.p y, hy, (hover y).symm⟩
  · rintro ⟨b, hb, hbx⟩
    have he : C.p (f.symm x) = b := by
      apply g.injective
      rw [← hover, Homeomorph.apply_symm_apply]
      exact hbx.symm
    exact ⟨f.symm x, by simpa only [Set.mem_preimage, he] using hb,
      Homeomorph.apply_symm_apply _ x⟩

/-- Surjectivity of the cover makes the descended homeomorphism unique. -/
theorem downstairs_unique (C : Cover) (f : Space ≃ₜ Space)
    {g k : Sphere ≃ₜ Sphere} (hg : ∀ x, C.p (f x) = g (C.p x))
    (hk : ∀ x, C.p (f x) = k (C.p x)) : g = k := by
  apply Homeomorph.ext
  intro b
  obtain ⟨x, rfl⟩ := C.surjective b
  exact (hg x).symm.trans (hk x)

end Topo.GenusTwoCoverInputs
