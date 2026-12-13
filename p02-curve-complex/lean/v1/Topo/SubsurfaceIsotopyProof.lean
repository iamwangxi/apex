import Topo.SubsurfaceAnnulus

/-! Intrinsic isotopy detection, including different sides of a separating cut. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.StandardSubsurfaceCurves
open SurfaceCurves GenusTwoInputs

theorem closed_self_intersection_zero (hPC : ParallelCopy) (c : GenusTwo.Curve) :
    intersection (classOf c) (classOf c) = 0 := by
  obtain ⟨d, hd, hiso⟩ := hPC c
  have he := (classOf_eq_iff c d).mpr hiso
  exact (intersection_zero_iff _ _).mpr ⟨c, d, rfl, he.symm, hd⟩

theorem disjoint_images {X Y : Type*} {f : Y → X} (hf : Function.Injective f)
    {A B : Set Y} (h : Disjoint A B) : Disjoint (f '' A) (f '' B) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
  have he : y = z := hf (hyx.trans hzx.symm)
  exact Set.disjoint_left.mp h hy (he.symm ▸ hz)

theorem disjoint_isotopic_local (hM : PolygonRegularity)
    (hJ : ClassicalInputs.JordanSchoenflies) (hAC : AnnulusCircleClassification)
    (hDA : DisjointIsotopicAnnulus) (hEB : InteriorCurveBaer)
    (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b e : Bool)
    (c d : Curve OneHoledTorus.Space) (u v : GenusTwo.Curve)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d)
    (hu : u.1 = D.include b '' c.1) (hv : v.1 = D.include e '' d.1)
    (hdis : Disjoint u.1 v.1) (hiso : Isotopic u.1 v.1) :
    b = e ∧ Isotopic c.1 d.1 := by
  have ha := hDA u v hdis hiso
  rw [hu, hv] at ha
  obtain ⟨hbe, hann⟩ := localized_annulus hM hJ hAC a D b e c d hc hd ha
  exact ⟨hbe, hEB c d hc.1 hd.1 (annulus_freeHomotopic hann)⟩

/-- The possibly intersecting same-side case. Intrinsic minimum attainment
and the independent disk/bigon proof make the selected images disjoint.
Neither L nor N is called. The annulus argument then recovers the class. -/
theorem same_side_isotopic_local
    (hM : PolygonRegularity) (hJ : ClassicalInputs.JordanSchoenflies)
    (hDS : DiskSchoenflies) (hB : GenusTwoInputs.BigonCriterion)
    (hE : ClosedCurveBaer) (hI : IncompressibleEssential)
    (hBP : BoundaryPreservation) (hGP : InteriorGeneralPosition)
    (hIB : InteriorBigonCriterion) (hAC : AnnulusCircleClassification)
    (hDA : DisjointIsotopicAnnulus) (hEB : InteriorCurveBaer) (hPC : ParallelCopy)
    (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b : Bool)
    (c d : Curve OneHoledTorus.Space) (u v : GenusTwo.Curve)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d)
    (hu : u.1 = D.include b '' c.1) (hv : v.1 = D.include b '' d.1)
    (hiso : Isotopic u.1 v.1) : Isotopic c.1 d.1 := by
  obtain ⟨c', d', hc', hd', hp, hq, ht, hm⟩ :=
    proper_minimal_representatives hBP hGP c d hc hd
  let u' := imageCurve hI a D b c' hp
  let v' := imageCurve hI a D b d' hq
  have huc : Isotopic u'.1 u.1 := image_isotopic hE a D b c' c u' u rfl hu
    ((classOf_eq_iff _ _).mp hc')
  have hvc : Isotopic v'.1 v.1 := image_isotopic hE a D b d' d v' v rfl hv
    ((classOf_eq_iff _ _).mp hd')
  have hiso' : Isotopic u'.1 v'.1 := huc.trans (hiso.trans hvc.symm)
  have hcl : classOf u' = classOf v' := (classOf_eq_iff _ _).mpr hiso'
  have hg0 : intersection (classOf u') (classOf v') = 0 := by
    rw [← hcl]
    exact closed_self_intersection_zero hPC u'
  have hmin := (minimal_image hM hJ hDS hB hIB a D b c' d' u' v'
    hp.1 hq.1 rfl rfl ht hm).2
  have hn0 : (c'.1 ∩ d'.1).ncard = 0 := by
    rw [hg0] at hmin
    exact_mod_cast hmin.symm
  have hd0 : Disjoint c'.1 d'.1 := Set.disjoint_iff_inter_eq_empty.mpr
    ((Set.ncard_eq_zero ht.1).mp hn0)
  have hdis : Disjoint u'.1 v'.1 := disjoint_images (D.include_embedding b).injective hd0
  have hlocal := (disjoint_isotopic_local hM hJ hAC hDA hEB
    a D b b c' d' u' v' hp hq rfl rfl hdis hiso').2
  apply (classOf_eq_iff c d).mp
  calc
    classOf c = classOf c' := hc'.symm
    _ = classOf d' := (classOf_eq_iff _ _).mpr hlocal
    _ = classOf d := hd'

theorem incompressibleIsotopy_of_bigon_annulus
    (hM : PolygonRegularity) (hJ : ClassicalInputs.JordanSchoenflies)
    (hDS : DiskSchoenflies) (hB : GenusTwoInputs.BigonCriterion)
    (hE : ClosedCurveBaer) (hI : IncompressibleEssential)
    (hBP : BoundaryPreservation) (hGP : InteriorGeneralPosition)
    (hIB : InteriorBigonCriterion) (hAC : AnnulusCircleClassification)
    (hDA : DisjointIsotopicAnnulus) (hEB : InteriorCurveBaer) (hPC : ParallelCopy) :
    IncompressibleIsotopy := by
  intro a D b e c d hc hd
  let u := imageCurve hI a D b c hc
  let v := imageCurve hI a D e d hd
  constructor
  · intro hiso
    change Isotopic u.1 v.1 at hiso
    by_cases hbe : b = e
    · subst e
      exact ⟨rfl, same_side_isotopic_local hM hJ hDS hB hE hI hBP hGP hIB
        hAC hDA hEB hPC a D b c d u v hc hd rfl rfl hiso⟩
    · have hdis : Disjoint u.1 v.1 := by
        have hu : u.1 ⊆ D.side b := by
          rw [← D.include_inside]; exact Set.image_mono hc.1
        have hv : v.1 ⊆ D.side e := by
          rw [← D.include_inside]; exact Set.image_mono hd.1
        cases b <;> cases e
        · exact (hbe rfl).elim
        · exact D.disjoint.mono hu hv
        · exact D.disjoint.symm.mono hu hv
        · exact (hbe rfl).elim
      exact disjoint_isotopic_local hM hJ hAC hDA hEB a D b e c d u v hc hd
        rfl rfl hdis hiso
  · rintro ⟨rfl, h⟩
    exact image_isotopic hE a D b c d u v rfl rfl h

end Topo.StandardSubsurfaceCurves
