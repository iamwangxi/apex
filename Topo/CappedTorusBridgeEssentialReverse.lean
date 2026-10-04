import Topo.CappedTorusBridgeEssential
import Topo.CappedTorusBridgeAnnulusDisk

/-! The peripheral exception is checked by an actual annulus--disk gluing.
No essentiality of the capping boundary is used. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open SurfaceCurves CappedTorusModel.CappedPolygon

theorem peripheral_capped_boundsDisk {Z : Set OneHoledTorus.Space}
    (h : AnnulusBetween Z OneHoledTorus.boundary) : BoundsDisk (capInclude '' Z) := by
  obtain ⟨f, hf, h0, h1⟩ := h
  have hi (z : Circle) (t : unitInterval) (ht : t ≠ 1) :
      f (z, t) ∈ OneHoledTorus.inside := by
    intro hz
    obtain ⟨w, hw⟩ := h1.ge hz
    have he : (w, 1) = (z, t) := hf.injective hw
    exact ht (congrArg Prod.snd he).symm
  have ha (z : Circle) (t : unitInterval) (ht : t ≠ 1) :
      (capInclude ∘ f) (z, t) ∉ Set.range filling := by
    intro hr
    have hp : capInclude (f (z, t)) ∈ capInclude '' OneHoledTorus.inside :=
      ⟨_, hi z t ht, rfl⟩
    rw [capInclude_inside_eq] at hp
    rw [filling_range] at hr
    change 1 / 2 < radius (capInclude (f (z, t))) at hp
    change radius (capInclude (f (z, t))) ≤ 1 / 2 at hr
    exact (not_le_of_gt hp) hr
  have he : Set.range (fun z ↦ (capInclude ∘ f) (z, 1)) =
      filling '' GenusTwo.diskBoundary := by
    change Set.range (capInclude ∘ (fun z ↦ f (z, 1))) = _
    rw [Set.range_comp, h1, filling_image_boundary]
  have hb := AnnulusDisk.boundsDisk_outer (capInclude ∘ f)
    (capInclude_isClosedEmbedding.isEmbedding.comp hf) filling
    filling_isClosedEmbedding.isEmbedding he ha
  change BoundsDisk (Set.range (capInclude ∘ (fun z ↦ f (z, 0)))) at hb
  rwa [Set.range_comp, h0] at hb

theorem proper_iff_capped_essential (hJ : GenusTwoSphereClassical.Jordan)
    (hT : GenusTwoInputs.TorusDichotomy) (c : Curve OneHoledTorus.Space)
    (hc : c.1 ⊆ OneHoledTorus.inside) :
    OneHoledTorus.Proper c ↔ ¬ BoundsDisk (capInclude '' c.1) := by
  refine ⟨proper_capped_not_boundsDisk hJ hT c, ?_⟩
  exact fun h ↦ ⟨hc, fun ha ↦ h (peripheral_capped_boundsDisk ha)⟩

theorem capped_essential_pullback (c : Curve Space)
    (hc : c.1 ⊆ capInclude '' OneHoledTorus.inside) :
    ∃ d : Curve OneHoledTorus.Space, OneHoledTorus.Proper d ∧ capInclude '' d.1 = c.1 := by
  obtain ⟨d, hd, he⟩ := curve_pullback capInclude
    capInclude_isClosedEmbedding.isEmbedding c (hc.trans (Set.image_subset_range _ _))
  have hdi : d.1 ⊆ OneHoledTorus.inside := by
    intro x hx
    have hcx : capInclude x ∈ c.1 := he.le ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hc hcx
    exact capInclude_injective hyx ▸ hy
  refine ⟨d, ⟨hdi, ?_⟩, he⟩
  intro ha
  apply c.2.2
  rw [← he]
  exact peripheral_capped_boundsDisk ha

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem boundsDisk_homeomorph_iff (e : X ≃ₜ Y) (Z : Set X) :
    BoundsDisk (e '' Z) ↔ BoundsDisk Z := by
  constructor
  · rintro ⟨f, hf, hb⟩
    refine ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf, ?_⟩
    rw [Set.image_comp, hb, Set.image_image]
    simp
  · rintro ⟨f, hf, hb⟩
    exact ⟨e ∘ f, e.isEmbedding.comp hf, by rw [Set.image_comp, hb]⟩

def curveAcross (e : X ≃ₜ Y) (c : Curve X) : Curve Y :=
  ⟨e '' c.1, by
    obtain ⟨w⟩ := c.2.1
    exact ⟨⟨e ∘ w.param, e.isEmbedding.comp w.embedding,
      by simp only [Set.range_comp, w.image]⟩⟩,
      fun hb ↦ c.2.2 ((boundsDisk_homeomorph_iff e c.1).mp hb)⟩

def standardCurve (hJ : GenusTwoSphereClassical.Jordan)
    (hT : GenusTwoInputs.TorusDichotomy) (c : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) : Curve CappedTorusModel.StandardTorus :=
  curveAcross standardHomeomorph (cappedCurve hJ hT c hc)

theorem standard_essential_pullback (c : Curve CappedTorusModel.StandardTorus)
    (hc : c.1 ⊆ standardInclude '' OneHoledTorus.inside) :
    ∃ d : Curve OneHoledTorus.Space, OneHoledTorus.Proper d ∧
      standardInclude '' d.1 = c.1 := by
  let b := curveAcross standardHomeomorph.symm c
  have hb : b.1 ⊆ capInclude '' OneHoledTorus.inside := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hc hx
    refine ⟨z, hz, ?_⟩
    change capInclude z = standardHomeomorph.symm x
    apply standardHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    exact hzx
  obtain ⟨d, hd, he⟩ := capped_essential_pullback b hb
  refine ⟨d, hd, ?_⟩
  change (standardHomeomorph ∘ capInclude) '' d.1 = c.1
  rw [Set.image_comp, he]
  change standardHomeomorph '' (standardHomeomorph.symm '' c.1) = c.1
  rw [Set.image_image]
  simp

end Topo.CappedTorusBridge
