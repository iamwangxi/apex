import Topo.CappedTorusBridgePushOff
import Topo.CappedTorusBridgeTransverse
import Topo.CappedTorusBridgeDiskAvoidance

/-! Intrinsic geometric intersection in the one-holed torus equals the intersection of the
images in the closed standard torus.  Both are `SurfaceCurves.intersection`, the infimum over
finite topologically transverse representatives (valued in `ℕ∞`). -/
noncomputable section
open Set Topology

namespace Topo.CappedTorusBridge
open SurfaceCurves CappedTorusModel CappedTorusModel.CappedPolygon

theorem mem_fillingDisk_iff (y : StandardTorus) :
    y ∈ fillingDisk ↔ radius (standardHomeomorph.symm y) ≤ 1 / 2 := by
  constructor
  · exact radius_le_of_mem_fillingDisk
  · intro h
    refine ⟨standardHomeomorph.symm y, ?_, by simp⟩
    rw [filling_range]; exact h

theorem fillingDisk_compl : fillingDiskᶜ = standardInclude '' OneHoledTorus.inside := by
  ext y
  rw [Set.mem_compl_iff, mem_fillingDisk_iff, not_le]
  constructor
  · intro h
    have hy : standardHomeomorph.symm y ∈ capInclude '' OneHoledTorus.inside := by
      rw [capInclude_inside_eq]; exact h
    obtain ⟨x, hx, hxy⟩ := hy
    refine ⟨x, hx, ?_⟩
    change standardHomeomorph (capInclude x) = y
    rw [hxy]; simp
  · rintro ⟨x, hx, rfl⟩
    have hy : capInclude x ∈ capInclude '' OneHoledTorus.inside := ⟨x, hx, rfl⟩
    rw [capInclude_inside_eq] at hy
    change 1 / 2 < radius (standardHomeomorph.symm (standardHomeomorph (capInclude x)))
    rw [Homeomorph.symm_apply_apply]; exact hy

theorem isOpen_inside : IsOpen OneHoledTorus.inside := by
  have h : OneHoledTorus.inside = capInclude ⁻¹' {y | 1 / 2 < radius y} := by
    rw [← capInclude_inside_eq, capInclude_injective.preimage_image]
  rw [h]
  exact (isOpen_lt continuous_const radius_continuous).preimage capInclude_continuous

theorem isOpen_standardInclude_inside : IsOpen (standardInclude '' OneHoledTorus.inside) := by
  rw [standardInclude_image, capInclude_inside_eq]
  exact standardHomeomorph.isOpenMap _ (isOpen_lt continuous_const radius_continuous)

theorem exists_motion_avoiding_pair (hJ : GenusTwoSphereClassical.Jordan)
    (u v : Curve StandardTorus) :
    ∃ Ψ : Motion StandardTorus,
      Disjoint (Ψ.slice 1 '' u.1) fillingDisk ∧ Disjoint (Ψ.slice 1 '' v.1) fillingDisk := by
  letI := standardCharts
  obtain ⟨wu⟩ := u.2.1
  obtain ⟨wv⟩ := v.2.1
  have hu : IsClosed u.1 := by
    rw [← wu.image]; exact (isCompact_range wu.embedding.continuous).isClosed
  have hv : IsClosed v.1 := by
    rw [← wv.image]; exact (isCompact_range wv.embedding.continuous).isClosed
  have hne := union_compl_nonempty hJ hv wu wv
  obtain ⟨Ψ, hΨ⟩ := exists_motion_avoiding_disk (u.1 ∪ v.1) (hu.union hv) hne
  rw [Set.image_union, Set.disjoint_union_left] at hΨ
  exact ⟨Ψ, hΨ⟩

variable (hJ : GenusTwoSphereClassical.Jordan) (hT : GenusTwoInputs.TorusDichotomy)
  (hE : StandardSubsurfaceCurves.InteriorCurveBaer) (hBP : StandardSubsurfaceCurves.BoundaryPreservation)
  (hC : ClosedTorusCurveBaer)

include hJ hT hE hBP hC

/-- lower bound: the closed intersection never exceeds the intrinsic one -/
theorem intersection_closed_le (c d : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d) :
    intersection (classOf (standardCurve hJ hT c hc)) (classOf (standardCurve hJ hT d hd)) ≤
      intersection (classOf c) (classOf d) := by
  letI := standardCharts
  refine le_sInf ?_
  rintro n ⟨c', d', hcc, hdd, ht, rfl⟩
  have hc' : OneHoledTorus.Proper c' := StandardSubsurfaceCurves.proper_of_classOf_eq hBP hc hcc
  have hd' : OneHoledTorus.Proper d' := StandardSubsurfaceCurves.proper_of_classOf_eq hBP hd hdd
  have hsc : (standardCurve hJ hT c' hc').1 = standardInclude '' c'.1 :=
    (standardInclude_image c'.1).symm
  have hsd : (standardCurve hJ hT d' hd').1 = standardInclude '' d'.1 :=
    (standardInclude_image d'.1).symm
  have htu : Transverse (standardCurve hJ hT c' hc').1 (standardCurve hJ hT d' hd').1 := by
    rw [hsc, hsd]
    exact StandardSubsurfaceCurves.transverse_map hJ standardInclude_isClosedEmbedding.isEmbedding ht
  have h1 := intersection_le_count _ _ htu
  rw [(standard_classOf_eq_iff hJ hT hE hC c' c hc' hc).mpr hcc,
    (standard_classOf_eq_iff hJ hT hE hC d' d hd' hd).mpr hdd] at h1
  refine h1.trans (le_of_eq ?_)
  rw [hsc, hsd, StandardSubsurfaceCurves.image_intersection_count standardInclude_isClosedEmbedding.injective]

/-- upper bound: representatives of a minimal closed pair can be pushed off the whole
filling disk and pulled back, with transversality and the number of crossings preserved -/
theorem intersection_le_closed (c d : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d) :
    intersection (classOf c) (classOf d) ≤
      intersection (classOf (standardCurve hJ hT c hc)) (classOf (standardCurve hJ hT d hd)) := by
  letI := standardCharts
  by_cases hne : (intersectionSpectrum (classOf (standardCurve hJ hT c hc))
      (classOf (standardCurve hJ hT d hd))).Nonempty
  · obtain ⟨u, v, hu, hv, ht, hmin⟩ := intersection_attained hne
    obtain ⟨Ψ, hΨu, hΨv⟩ := exists_motion_avoiding_pair hJ u v
    let H := Ψ.slice 1
    let u' : Curve StandardTorus := u.mapHomeomorph H
    let v' : Curve StandardTorus := v.mapHomeomorph H
    have hu'u : classOf u' = classOf u :=
      (classOf_eq_iff u' u).mpr (Isotopic.symm ⟨Ψ, rfl⟩)
    have hv'v : classOf v' = classOf v :=
      (classOf_eq_iff v' v).mpr (Isotopic.symm ⟨Ψ, rfl⟩)
    have ht' : Transverse u'.1 v'.1 := StandardSubsurfaceCurves.transverse_map hJ H.isEmbedding ht
    have hsu : u'.1 ⊆ standardInclude '' OneHoledTorus.inside := fun y hy ↦ by
      rw [← fillingDisk_compl]; exact Set.disjoint_left.mp hΨu hy
    have hsv : v'.1 ⊆ standardInclude '' OneHoledTorus.inside := fun y hy ↦ by
      rw [← fillingDisk_compl]; exact Set.disjoint_left.mp hΨv hy
    obtain ⟨c₂, hc₂, hc₂e⟩ := standard_essential_pullback u' hsu
    obtain ⟨d₂, hd₂, hd₂e⟩ := standard_essential_pullback v' hsv
    have hsc : standardCurve hJ hT c₂ hc₂ = u' :=
      Subtype.ext ((standardInclude_image c₂.1).symm.trans hc₂e)
    have hsd : standardCurve hJ hT d₂ hd₂ = v' :=
      Subtype.ext ((standardInclude_image d₂.1).symm.trans hd₂e)
    have hcc : classOf c₂ = classOf c := by
      apply (standard_classOf_eq_iff hJ hT hE hC c₂ c hc₂ hc).mp
      rw [hsc, hu'u, hu]
    have hdd : classOf d₂ = classOf d := by
      apply (standard_classOf_eq_iff hJ hT hE hC d₂ d hd₂ hd).mp
      rw [hsd, hv'v, hv]
    have htr : Transverse c₂.1 d₂.1 := by
      apply transverse_of_image standardInclude_isClosedEmbedding.isEmbedding
        isOpen_inside isOpen_standardInclude_inside (fun x hx ↦ hc₂.1 hx.1)
      rw [hc₂e, hd₂e]
      exact ht'
    have h1 := intersection_le_count c₂ d₂ htr
    rw [hcc, hdd] at h1
    refine h1.trans (le_of_eq ?_)
    rw [hmin]
    congr 1
    have e1 : (standardInclude '' c₂.1 ∩ standardInclude '' d₂.1).ncard =
        (c₂.1 ∩ d₂.1).ncard :=
      StandardSubsurfaceCurves.image_intersection_count standardInclude_isClosedEmbedding.injective _ _
    have e2 : (H '' u.1 ∩ H '' v.1).ncard = (u.1 ∩ v.1).ncard :=
      StandardSubsurfaceCurves.image_intersection_count H.injective _ _
    rw [← e1, hc₂e, hd₂e]
    exact e2
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold intersection
    rw [hne, sInf_empty]
    exact le_top

theorem intersection_closed_eq (c d : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d) :
    intersection (classOf c) (classOf d) =
      intersection (classOf (standardCurve hJ hT c hc)) (classOf (standardCurve hJ hT d hd)) :=
  le_antisymm (intersection_le_closed hJ hT hE hBP hC c d hc hd)
    (intersection_closed_le hJ hT hE hBP hC c d hc hd)

end Topo.CappedTorusBridge
