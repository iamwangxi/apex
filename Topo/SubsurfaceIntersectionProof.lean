import Topo.SubsurfaceCurveGeometry

/-! Independent bigon localization and preservation of geometric intersection. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.StandardSubsurfaceCurves
open SurfaceCurves GenusTwoInputs

theorem proper_homeomorph (hBP : BoundaryPreservation)
    (c : Curve OneHoledTorus.Space) (hc : OneHoledTorus.Proper c)
    (h : OneHoledTorus.Space ≃ₜ OneHoledTorus.Space) :
    OneHoledTorus.Proper (c.mapHomeomorph h) := by
  have hi : h '' OneHoledTorus.inside = OneHoledTorus.inside := by
    rw [OneHoledTorus.inside, h.image_compl, hBP h]
  refine ⟨?_, ?_⟩
  · change h '' c.1 ⊆ OneHoledTorus.inside
    rw [← hi]
    exact Set.image_mono hc.1
  · intro ha
    have hb := annulus_map h.symm.isEmbedding ha
    change AnnulusBetween (h.symm '' (h '' c.1))
      (h.symm '' OneHoledTorus.boundary) at hb
    rw [hBP h.symm, Set.image_image] at hb
    exact hc.2 (by simpa using hb)

theorem proper_of_classOf_eq (hBP : BoundaryPreservation)
    {c d : Curve OneHoledTorus.Space} (hc : OneHoledTorus.Proper c)
    (hd : classOf d = classOf c) : OneHoledTorus.Proper d := by
  obtain ⟨H, hH⟩ := ((classOf_eq_iff d c).mp hd).symm
  have h := proper_homeomorph hBP c hc (H.slice 1)
  have he : c.mapHomeomorph (H.slice 1) = d := Subtype.ext hH
  exact he ▸ h

def imageCurve (hI : IncompressibleEssential) (a : GenusTwo.Curve) (D : GenusTwo.Cut a)
    (b : Bool) (c : Curve OneHoledTorus.Space) (hc : OneHoledTorus.Proper c) :
    GenusTwo.Curve :=
  ⟨D.include b '' c.1, by
    obtain ⟨w⟩ := c.2.1
    exact ⟨⟨D.include b ∘ w.param, (D.include_embedding b).comp w.embedding,
      by simp only [Set.range_comp, w.image]⟩⟩, hI a D b c hc⟩

/-- Extending the *curve homotopy* through the inclusion, followed by the
already reviewed closed-surface Baer input, deals with boundary motion.
No extension of an arbitrary boundary-moving homeomorphism is assumed. -/
theorem image_isotopic (hE : ClosedCurveBaer)
    (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b : Bool)
    (c d : Curve OneHoledTorus.Space) (u v : GenusTwo.Curve)
    (hu : u.1 = D.include b '' c.1) (hv : v.1 = D.include b '' d.1)
    (h : Isotopic c.1 d.1) : Isotopic u.1 v.1 := by
  obtain ⟨w⟩ := c.2.1
  apply hE u v
  rw [hu, hv]
  exact freeHomotopic_map (D.include_embedding b) (isotopic_freeHomotopic w h)

/-- A disk whose entire boundary is in one cut side cannot cross the
essential cutting circle. This is the independent geometric core of N. -/
theorem disk_in_side (hM : PolygonRegularity) (hJ : ClassicalInputs.JordanSchoenflies)
    (hDS : DiskSchoenflies) (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b : Bool)
    (f : GenusTwo.Disk → GenusTwo.Space) (hf : IsEmbedding f)
    (hb : f '' GenusTwo.diskBoundary ⊆ D.side b) : Set.range f ⊆ D.side b := by
  have : T2Space GenusTwo.Space := hM.1
  let : ChartedSpace ℂ GenusTwo.Space := hM.2.2.some
  have hd : Disjoint a.1 (f '' GenusTwo.diskBoundary) := by
    apply Set.disjoint_left.mpr
    intro p hp hpf
    exact D.side_avoids b (hb hpf) hp
  have hr := essential_avoids_disk hJ hDS a f hf hd
  have hc : Set.range f ⊆ D.side false ∪ D.side true := by
    rw [D.cover]
    exact hr.subset_compl_left
  let x := GenusTwo.boundaryPoint (1 : Circle)
  have hx : x ∈ GenusTwo.diskBoundary := Circle.norm_coe _
  have hxb : f x ∈ D.side b := hb ⟨x, hx, rfl⟩
  rcases (isPreconnected_range hf.continuous).subset_or_subset
      (D.open_side false) (D.open_side true) D.disjoint hc with h | h
  · cases b
    · exact h
    · exact (Set.disjoint_left.mp D.disjoint (h ⟨x, rfl⟩) hxb).elim
  · cases b
    · exact (Set.disjoint_left.mp D.disjoint hxb (h ⟨x, rfl⟩)).elim
    · exact h

theorem bigon_pullback (hM : PolygonRegularity) (hJ : ClassicalInputs.JordanSchoenflies)
    (hDS : DiskSchoenflies) (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b : Bool)
    (c d : Curve OneHoledTorus.Space)
    (hc : c.1 ⊆ OneHoledTorus.inside) (hd : d.1 ⊆ OneHoledTorus.inside)
    (h : EmptyBigon (D.include b '' c.1) (D.include b '' d.1)) :
    EmptyBigon c.1 d.1 := by
  obtain ⟨f, hf, h0, h1, hdis⟩ := h
  have hside : D.include b '' (c.1 ∪ d.1) ⊆ D.side b := by
    rw [← D.include_inside]
    exact Set.image_mono (Set.union_subset hc hd)
  have hb : f '' GenusTwo.diskBoundary ⊆ D.side b := by
    have hb := bigon_boundary_subset h0 h1
    rw [← Set.image_union] at hb
    exact hb.trans hside
  have hr : Set.range f ⊆ Set.range (D.include b) := by
    rw [D.include_range]
    exact (disk_in_side hM hJ hDS a D b f hf hb).trans subset_closure
  obtain ⟨g, hg, heq⟩ := embedding_factor (D.include b) (D.include_embedding b) f hf hr
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · rintro y ⟨t, rfl⟩
    obtain ⟨z, hz, hzg⟩ := h0 ⟨t, rfl⟩
    change g (halfBoundary 1 t) ∈ c.1
    exact (D.include_embedding b).injective (hzg.trans (heq _).symm) ▸ hz
  · rintro y ⟨t, rfl⟩
    obtain ⟨z, hz, hzg⟩ := h1 ⟨t, rfl⟩
    change g (halfBoundary (-1) t) ∈ d.1
    exact (D.include_embedding b).injective (hzg.trans (heq _).symm) ▸ hz
  · apply Set.disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hy
    apply Set.disjoint_left.mp hdis ⟨x, hx, rfl⟩
    rcases hy with hy | hy
    · exact Or.inl ⟨g x, hy, heq x⟩
    · exact Or.inr ⟨g x, hy, heq x⟩

/-- Intrinsically minimal interior representatives remain minimal in the
closed surface. The proof uses disk localization and both bigon criteria;
it does not use L or N. -/
theorem minimal_image (hM : PolygonRegularity) (hJ : ClassicalInputs.JordanSchoenflies)
    (hDS : DiskSchoenflies) (hB : GenusTwoInputs.BigonCriterion)
    (hIB : InteriorBigonCriterion) (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b : Bool)
    (c d : Curve OneHoledTorus.Space) (u v : GenusTwo.Curve)
    (hc : c.1 ⊆ OneHoledTorus.inside) (hd : d.1 ⊆ OneHoledTorus.inside)
    (hu : u.1 = D.include b '' c.1) (hv : v.1 = D.include b '' d.1)
    (ht : Transverse c.1 d.1)
    (hm : intersection (classOf c) (classOf d) = ((c.1 ∩ d.1).ncard : ℕ∞)) :
    Transverse u.1 v.1 ∧
      intersection (classOf u) (classOf v) = ((c.1 ∩ d.1).ncard : ℕ∞) := by
  have : T2Space GenusTwo.Space := hM.1
  let : ChartedSpace ℂ GenusTwo.Space := hM.2.2.some
  have hti : Transverse u.1 v.1 := by
    rw [hu, hv]
    exact transverse_map hJ (D.include_embedding b) ht
  have hnb := (hIB c d hc hd ht).mp hm
  have hng : ¬ EmptyBigon u.1 v.1 := by
    rw [hu, hv]
    exact fun h ↦ hnb (bigon_pullback hM hJ hDS a D b c d hc hd h)
  refine ⟨hti, ?_⟩
  rw [(hB u v hti).mpr hng, hu, hv,
    image_intersection_count (D.include_embedding b).injective]

theorem proper_minimal_representatives (hBP : BoundaryPreservation)
    (hGP : InteriorGeneralPosition) (c d : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d) :
    ∃ c' d' : Curve OneHoledTorus.Space,
      classOf c' = classOf c ∧ classOf d' = classOf d ∧
      OneHoledTorus.Proper c' ∧ OneHoledTorus.Proper d' ∧
      Transverse c'.1 d'.1 ∧
      intersection (classOf c') (classOf d') = ((c'.1 ∩ d'.1).ncard : ℕ∞) := by
  obtain ⟨c', d', hc', hd', ht, hm⟩ := intersection_attained (hGP c d hc.1 hd.1)
  exact ⟨c', d', hc', hd', proper_of_classOf_eq hBP hc hc',
    proper_of_classOf_eq hBP hd hd', ht, by simpa only [hc', hd'] using hm⟩

theorem subsurfaceIntersection_of_bigon
    (hM : PolygonRegularity) (hJ : ClassicalInputs.JordanSchoenflies)
    (hDS : DiskSchoenflies) (hB : GenusTwoInputs.BigonCriterion)
    (hE : ClosedCurveBaer) (hI : IncompressibleEssential)
    (hBP : BoundaryPreservation) (hGP : InteriorGeneralPosition)
    (hIB : InteriorBigonCriterion) : SubsurfaceIntersection := by
  intro a D b c d u v hc hd hu hv
  obtain ⟨c', d', hc', hd', hp, hq, ht, hm⟩ :=
    proper_minimal_representatives hBP hGP c d hc hd
  let u' := imageCurve hI a D b c' hp
  let v' := imageCurve hI a D b d' hq
  have huc : classOf u' = classOf u := (classOf_eq_iff _ _).mpr
    (image_isotopic hE a D b c' c u' u rfl hu ((classOf_eq_iff _ _).mp hc'))
  have hvc : classOf v' = classOf v := (classOf_eq_iff _ _).mpr
    (image_isotopic hE a D b d' d v' v rfl hv ((classOf_eq_iff _ _).mp hd'))
  have hmin := (minimal_image hM hJ hDS hB hIB a D b c' d' u' v'
    hp.1 hq.1 rfl rfl ht hm).2
  calc
    intersection (classOf u) (classOf v) = intersection (classOf u') (classOf v') := by
      rw [huc, hvc]
    _ = ((c'.1 ∩ d'.1).ncard : ℕ∞) := hmin
    _ = intersection (classOf c') (classOf d') := hm.symm
    _ = intersection (classOf c) (classOf d) := by rw [hc', hd']

end Topo.StandardSubsurfaceCurves
