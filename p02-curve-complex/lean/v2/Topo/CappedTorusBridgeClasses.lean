import Topo.CappedTorusBridgeEssentialReverse
import Topo.CappedTorusBridgeRetraction
import Mathlib.Topology.Connected.LocallyPathConnected

/-! Ambient classes of proper curves before and after capping. The hard
direction passes through a punctured homotopy and the literal retraction. -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open SurfaceCurves CappedTorusModel.CappedPolygon CappedTorusModel.PointCorrection

/-- Closed-torus topological Baer: Epstein (1966), Theorem 2.1, with
Appendix A1 for topological embeddings; every torus circle is two-sided.
Farb--Margalit Propositions 1.10--1.11, pp. 34--35, are secondary
smooth-model references (the torus proof is only called similar).
This CLOSED-surface input uses unparametrized circle images and Motion. -/
def ClosedTorusCurveBaer : Prop :=
  ∀ c d : Curve CappedTorusModel.StandardTorus, FreeHomotopic c.1 d.1 → Isotopic c.1 d.1

theorem standardInclude_image (Z : Set OneHoledTorus.Space) :
    standardInclude '' Z = standardHomeomorph '' (capInclude '' Z) := by
  rw [Set.image_image]
  rfl

theorem standard_complement_pathConnected (hT : GenusTwoInputs.TorusDichotomy)
    (d : Curve OneHoledTorus.Space) (hd : OneHoledTorus.Proper d) :
    IsPathConnected (standardInclude '' d.1)ᶜ := by
  letI := standardCharts
  letI : LocallyPathConnectedSpace CappedTorusModel.StandardTorus :=
    ChartedSpace.locallyPathConnectedSpace ℂ CappedTorusModel.StandardTorus
  obtain ⟨w⟩ := d.2.1
  have hclosed : IsClosed (standardInclude '' d.1) := by
    rw [← w.image, ← Set.range_comp]
    exact (isCompact_range (standardInclude_isClosedEmbedding.continuous.comp
      w.embedding.continuous)).isClosed
  apply hclosed.isOpen_compl.isConnected_iff_isPathConnected.mp
  refine ⟨⟨standardCenter, ?_⟩, ?_⟩
  · rintro ⟨x, _, hx⟩
    exact standardInclude_ne_center x hx
  · rw [standardInclude_image, ← standardHomeomorph.image_compl]
    exact (cap_complement_preconnected d.1 hd.1 ((hT d hd.1).resolve_left hd.2)).image
      _ standardHomeomorph.continuous.continuousOn

/-- A closed ambient isotopy of proper curves supplies a homotopy in the
compact one-holed torus. Intermediate curves need not remain embedded
after the retraction; ambient isotopy is obtained afterwards by Baer. -/
theorem closed_isotopy_freeHomotopic (hT : GenusTwoInputs.TorusDichotomy)
    (c d : Curve OneHoledTorus.Space) (hc : OneHoledTorus.Proper c)
    (hd : OneHoledTorus.Proper d)
    (h : Isotopic (standardInclude '' c.1) (standardInclude '' d.1)) :
    FreeHomotopic c.1 d.1 := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨w⟩ := c.2.1
  let a : C(Circle, CappedTorusModel.StandardTorus) :=
    ⟨standardInclude ∘ w.param,
      standardInclude_isClosedEmbedding.continuous.comp w.embedding.continuous⟩
  let b : C(Circle, CappedTorusModel.StandardTorus) :=
    ⟨H.slice 1 ∘ a, (H.slice 1).continuous.comp a.continuous⟩
  have hbimage : Set.range b = standardInclude '' d.1 := by
    change Set.range (H.slice 1 ∘ (standardInclude ∘ w.param)) = _
    rw [Set.range_comp, Set.range_comp, w.image, hH]
  have hbi : IsEmbedding b := (H.slice 1).isEmbedding.comp
    (standardInclude_isClosedEmbedding.isEmbedding.comp w.embedding)
  obtain ⟨v, hv, hev⟩ := StandardSubsurfaceCurves.embedding_factor standardInclude
    standardInclude_isClosedEmbedding.isEmbedding b hbi (by
      rw [hbimage]; exact Set.image_subset_range _ _)
  have hvimage : Set.range v = d.1 := by
    apply Set.image_injective.mpr standardInclude_isClosedEmbedding.injective
    rw [← Set.range_comp, ← hbimage]
    exact congrArg Set.range (funext hev)
  let vb : CircleWitness d.1 := ⟨v, hv, hvimage⟩
  have ha (z : Circle) : a z ≠ standardCenter := standardInclude_ne_center (w.param z)
  have hb (z : Circle) : b z ≠ standardCenter := by
    rw [← hev]
    exact standardInclude_ne_center (v z)
  have hHp : H.slice 1 standardCenter ∉ standardInclude '' d.1 := by
    rw [← hH]
    rintro ⟨x, ⟨y, _, hyx⟩, hx⟩
    have hy : standardInclude y = standardCenter :=
      hyx.trans ((H.slice 1).injective hx)
    exact standardInclude_ne_center y hy
  have hp : standardCenter ∉ standardInclude '' d.1 := by
    rintro ⟨x, _, hx⟩
    exact standardInclude_ne_center x hx
  have hj := (standard_complement_pathConnected hT d hd).joinedIn
    (H.slice 1 standardCenter) hHp standardCenter hp
  obtain ⟨F⟩ := punctured_homotopy_of_complement_path standardCenter a b ha hb H
    (fun _ ↦ rfl) hj.somePath (fun t ↦ by
      rw [hbimage]; exact hj.somePath_mem t)
  refine ⟨w, vb, ⟨{
    toFun := fun x ↦ standardRetract (F x)
    continuous_toFun := standardRetract.continuous.comp F.continuous_toFun
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro z
    rw [ContinuousMap.Homotopy.apply_zero]
    exact standardRetract_eq (w.param z) (ha z)
  · intro z
    rw [ContinuousMap.Homotopy.apply_one]
    change standardRetract (⟨b z, hb z⟩ : Punctured standardCenter) = v z
    have he : (⟨b z, hb z⟩ : Punctured standardCenter) =
        standardPuncturedInclude (v z) := Subtype.ext (hev z).symm
    rw [he, standardRetract_include]

theorem standard_isotopic_iff (hJ : GenusTwoSphereClassical.Jordan)
    (hT : GenusTwoInputs.TorusDichotomy) (hE : StandardSubsurfaceCurves.InteriorCurveBaer)
    (hC : ClosedTorusCurveBaer) (c d : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d) :
    Isotopic (standardInclude '' c.1) (standardInclude '' d.1) ↔ Isotopic c.1 d.1 := by
  constructor
  · exact fun h ↦ hE c d hc.1 hd.1 (closed_isotopy_freeHomotopic hT c d hc hd h)
  · intro h
    have hf := StandardSubsurfaceCurves.freeHomotopic_map standardInclude_isClosedEmbedding.isEmbedding
      (StandardSubsurfaceCurves.isotopic_freeHomotopic c.2.1.some h)
    have hi := hC (standardCurve hJ hT c hc) (standardCurve hJ hT d hd)
    have hsc : (standardCurve hJ hT c hc).1 = standardInclude '' c.1 :=
      (standardInclude_image c.1).symm
    have hsd : (standardCurve hJ hT d hd).1 = standardInclude '' d.1 :=
      (standardInclude_image d.1).symm
    rw [hsc, hsd] at hi
    exact hi hf

theorem standard_classOf_eq_iff (hJ : GenusTwoSphereClassical.Jordan)
    (hT : GenusTwoInputs.TorusDichotomy) (hE : StandardSubsurfaceCurves.InteriorCurveBaer)
    (hC : ClosedTorusCurveBaer) (c d : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d) :
    classOf (standardCurve hJ hT c hc) = classOf (standardCurve hJ hT d hd) ↔
      classOf c = classOf d := by
  rw [classOf_eq_iff, classOf_eq_iff]
  change Isotopic (standardHomeomorph '' (capInclude '' c.1))
    (standardHomeomorph '' (capInclude '' d.1)) ↔ Isotopic c.1 d.1
  rw [← standardInclude_image, ← standardInclude_image]
  exact standard_isotopic_iff hJ hT hE hC c d hc hd

end Topo.CappedTorusBridge
