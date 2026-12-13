import Topo.SubsurfaceIntersectionProof

/-! Annulus localization and the nonperipheral exception at the cutting boundary. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.StandardSubsurfaceCurves
open SurfaceCurves GenusTwoInputs

/-- Invariance of domain, using the already available local homeomorphism
`Circle.exp`, proves openness of the interior of any embedded annulus. -/
theorem annulusInterior_open (hM : PolygonRegularity)
    (hJ : ClassicalInputs.JordanSchoenflies) (f : Cylinder → GenusTwo.Space)
    (hf : IsEmbedding f) : IsOpen (f '' cylinderInterior) := by
  let : ChartedSpace ℂ GenusTwo.Space := hM.2.2.some
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨q, hq, rfl⟩
  obtain ⟨k, hk, hek⟩ := isLocalHomeomorph_circleExp (Complex.arg (q.1 : ℂ))
  let P := Complex.equivRealProdCLM.toHomeomorph
  let U : Set ℂ := P ⁻¹' (k.source ×ˢ Set.Ioo (0 : ℝ) 1)
  have hU : IsOpen U := (k.open_source.prod isOpen_Ioo).preimage P.continuous
  let g : C(U, GenusTwo.Space) := {
    toFun := fun z ↦ f (Circle.exp (P z.1).1,
      ⟨(P z.1).2, z.2.2.1.le, z.2.2.2.le⟩)
    continuous_toFun := hf.continuous.comp
      ((Circle.exp.continuous.comp (P.continuous.comp continuous_subtype_val).fst).prodMk
        ((P.continuous.comp continuous_subtype_val).snd.subtype_mk _)) }
  have hgi : Function.Injective g := by
    intro z w hz
    have he := hf.injective hz
    have he1 : Circle.exp (P z.1).1 = Circle.exp (P w.1).1 := congrArg Prod.fst he
    have he2 : (P z.1).2 = (P w.1).2 := congrArg (fun p : Cylinder ↦ (p.2 : ℝ)) he
    have he1' : (P z.1).1 = (P w.1).1 :=
      k.injOn z.2.1 w.2.1 (by simpa only [← hek] using he1)
    exact Subtype.ext (P.injective (Prod.ext he1' he2))
  have hO : IsOpen (Set.range g) := by
    rw [← Set.image_univ]
    exact GenusTwoPreimages.surface_invariance_of_domain hJ hU g hgi _ isOpen_univ
  refine ⟨Set.range g, ?_, hO, ?_⟩
  · rintro y ⟨z, rfl⟩
    refine ⟨(Circle.exp (P z.1).1, ⟨(P z.1).2, z.2.2.1.le, z.2.2.2.le⟩), ?_, rfl⟩
    exact ⟨ne_of_gt z.2.2.1, ne_of_lt z.2.2.2⟩
  · have ht0 : 0 < (q.2 : ℝ) := lt_of_le_of_ne q.2.2.1 (by
      intro h; exact hq.1 (Subtype.ext h.symm))
    have ht1 : (q.2 : ℝ) < 1 := lt_of_le_of_ne q.2.2.2 (by
      intro h; exact hq.2 (Subtype.ext h))
    let z : U := ⟨P.symm (Complex.arg (q.1 : ℂ), (q.2 : ℝ)), by
      change P (P.symm _) ∈ k.source ×ˢ Set.Ioo (0 : ℝ) 1
      rw [Homeomorph.apply_symm_apply]
      exact ⟨hk, ht0, ht1⟩⟩
    refine ⟨z, ?_⟩
    change f (Circle.exp (P z.1).1, _) = f q
    congr 1
    apply Prod.ext
    · change Circle.exp (P (P.symm _)).1 = q.1
      rw [Homeomorph.apply_symm_apply, Circle.exp_arg]
    · apply Subtype.ext
      change (P z.1).2 = (q.2 : ℝ)
      dsimp only [z]
      rw [Homeomorph.apply_symm_apply]

theorem connected_subset_side (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b : Bool)
    (S : Set GenusTwo.Space) (hS : IsPreconnected S) (havoid : S ⊆ a.1ᶜ)
    (hx : (S ∩ D.side b).Nonempty) : S ⊆ D.side b := by
  obtain ⟨x, hxS, hxb⟩ := hx
  have hc : S ⊆ D.side false ∪ D.side true := by rw [D.cover]; exact havoid
  rcases hS.subset_or_subset (D.open_side false) (D.open_side true) D.disjoint hc with h | h
  · cases b
    · exact h
    · exact (Set.disjoint_left.mp D.disjoint (h hxS) hxb).elim
  · cases b
    · exact (Set.disjoint_left.mp D.disjoint hxb (h hxS)).elim
    · exact h

/-- An annulus from a circle in a side to the cutting boundary is already
contained in that side's closure. This handles the peripheral exception. -/
theorem annulus_to_boundary_range (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b : Bool)
    (f : Cylinder → GenusTwo.Space) (hf : IsEmbedding f)
    (h0 : Set.range (fun z ↦ f (z, 0)) ⊆ D.side b)
    (h1 : Set.range (fun z ↦ f (z, 1)) = a.1) :
    Set.range f ⊆ closure (D.side b) := by
  let S : Set Cylinder := Set.univ ×ˢ Set.Iio (1 : unitInterval)
  have hS : IsPreconnected (f '' S) :=
    (isPreconnected_univ.prod isPreconnected_Iio).image f hf.continuous.continuousOn
  have hav : f '' S ⊆ a.1ᶜ := by
    rintro y ⟨p, hp, rfl⟩ hy
    obtain ⟨z, hz⟩ := h1.ge hy
    have he := hf.injective hz
    have ht : p.2 = 1 := (congrArg Prod.snd he).symm
    exact hp.2.ne ht
  have hx : (f '' S ∩ D.side b).Nonempty :=
    ⟨f (1, 0), ⟨(1, 0), ⟨Set.mem_univ _, by norm_num⟩, rfl⟩, h0 ⟨1, rfl⟩⟩
  have hside := connected_subset_side a D b (f '' S) hS hav hx
  rintro y ⟨p, rfl⟩
  by_cases ht : p.2 = 1
  · have ha : f p ∈ a.1 := h1.le ⟨p.1, by cases p; simp_all⟩
    rw [← D.include_boundary b] at ha
    obtain ⟨z, _, hzf⟩ := ha
    rw [← hzf]
    exact (D.chart b z).2
  · exact subset_closure (hside ⟨p, ⟨Set.mem_univ _,
      lt_of_le_of_ne (show p.2 ≤ (1 : unitInterval) from p.2.2.2) ht⟩,
      rfl⟩)

theorem image_not_annulus_boundary (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b : Bool)
    (c : Curve OneHoledTorus.Space) (hc : OneHoledTorus.Proper c) :
    ¬ AnnulusBetween (D.include b '' c.1) a.1 := by
  intro h
  apply hc.2
  have h' : AnnulusBetween (D.include b '' c.1)
      (D.include b '' OneHoledTorus.boundary) := by rwa [D.include_boundary]
  apply annulus_pullback (D.include_embedding b) h'
  intro f hf h0 h1
  rw [D.include_range]
  apply annulus_to_boundary_range a D b f hf
  · rw [h0, ← D.include_inside]
    exact Set.image_mono hc.1
  · simpa only [D.include_boundary] using h1

/-- If the cutting circle met the annulus, connectedness puts the whole
circle in its interior. Annulus classification would make the first end
peripheral, contradicting the preceding, independently proved lemma. -/
theorem annulus_avoids_cut (hM : PolygonRegularity)
    (hJ : ClassicalInputs.JordanSchoenflies) (hAC : AnnulusCircleClassification)
    (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b e : Bool)
    (c d : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d)
    (f : Cylinder → GenusTwo.Space) (hf : IsEmbedding f)
    (h0 : Set.range (fun z ↦ f (z, 0)) = D.include b '' c.1)
    (h1 : Set.range (fun z ↦ f (z, 1)) = D.include e '' d.1) :
    Disjoint a.1 (Set.range f) := by
  have : T2Space GenusTwo.Space := hM.1
  have hO := annulusInterior_open hM hJ f hf
  have hE : IsOpen (Set.range f)ᶜ := (isCompact_range hf.continuous).isClosed.isOpen_compl
  have hdis : Disjoint (f '' cylinderInterior) (Set.range f)ᶜ := by
    apply Set.disjoint_left.mpr
    rintro y ⟨p, _, rfl⟩ hy
    exact hy ⟨p, rfl⟩
  have hcov : a.1 ⊆ f '' cylinderInterior ∪ (Set.range f)ᶜ := by
    intro y hy
    by_cases hr : y ∈ Set.range f
    · obtain ⟨p, rfl⟩ := hr
      left
      refine ⟨p, ⟨?_, ?_⟩, rfl⟩
      · intro ht
        have he : f p ∈ D.include b '' c.1 := h0.le ⟨p.1, by cases p; simp_all⟩
        have hs : f p ∈ D.side b := by
          rw [← D.include_inside]; exact Set.image_mono hc.1 he
        exact D.side_avoids b hs hy
      · intro ht
        have he : f p ∈ D.include e '' d.1 := h1.le ⟨p.1, by cases p; simp_all⟩
        have hs : f p ∈ D.side e := by
          rw [← D.include_inside]; exact Set.image_mono hd.1 he
        exact D.side_avoids e hs hy
    · exact Or.inr hr
  rcases a.preconnected.subset_or_subset hO hE hdis hcov with hin | hout
  · have hr : a.1 ⊆ Set.range f := by
      rintro y hy
      obtain ⟨p, _, hp⟩ := hin hy
      exact ⟨p, hp⟩
    obtain ⟨r, hr, hra⟩ := curve_pullback f hf a hr
    have hri : r.1 ⊆ cylinderInterior := by
      intro p hp
      have hp' : f p ∈ a.1 := by
        rw [hr] at hp
        exact hp
      obtain ⟨q, hq, hqp⟩ := hin hp'
      exact hf.injective hqp ▸ hq
    have ha := annulus_map hf (hAC r hri)
    have he0 : f '' cylinderEnd 0 = D.include b '' c.1 := by
      simpa only [cylinderEnd, ← Set.range_comp, Function.comp_def] using h0
    rw [he0, hra] at ha
    exact (image_not_annulus_boundary a D b c hc ha).elim
  · exact Set.disjoint_left.mpr (fun _ hy hr ↦ hout hy hr)

theorem annulus_in_side (hM : PolygonRegularity)
    (hJ : ClassicalInputs.JordanSchoenflies) (hAC : AnnulusCircleClassification)
    (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b e : Bool)
    (c d : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d)
    (f : Cylinder → GenusTwo.Space) (hf : IsEmbedding f)
    (h0 : Set.range (fun z ↦ f (z, 0)) = D.include b '' c.1)
    (h1 : Set.range (fun z ↦ f (z, 1)) = D.include e '' d.1) :
    Set.range f ⊆ D.side b := by
  have ha := annulus_avoids_cut hM hJ hAC a D b e c d hc hd f hf h0 h1
  apply connected_subset_side a D b (Set.range f) (isPreconnected_range hf.continuous)
    ha.subset_compl_left
  refine ⟨f (1, 0), ⟨(1, 0), rfl⟩, ?_⟩
  rw [← D.include_inside]
  exact Set.image_mono hc.1 (h0.le ⟨1, rfl⟩)

theorem localized_annulus (hM : PolygonRegularity)
    (hJ : ClassicalInputs.JordanSchoenflies) (hAC : AnnulusCircleClassification)
    (a : GenusTwo.Curve) (D : GenusTwo.Cut a) (b e : Bool)
    (c d : Curve OneHoledTorus.Space)
    (hc : OneHoledTorus.Proper c) (hd : OneHoledTorus.Proper d)
    (h : AnnulusBetween (D.include b '' c.1) (D.include e '' d.1)) :
    b = e ∧ AnnulusBetween c.1 d.1 := by
  obtain ⟨f, hf, h0, h1⟩ := h
  have hside := annulus_in_side hM hJ hAC a D b e c d hc hd f hf h0 h1
  have hxb : f (1, 1) ∈ D.side b := hside ⟨(1, 1), rfl⟩
  have hxe : f (1, 1) ∈ D.side e := by
    rw [← D.include_inside]
    exact Set.image_mono hd.1 (h1.le ⟨1, rfl⟩)
  have hbe : b = e := by
    cases b <;> cases e
    · rfl
    · exact (Set.disjoint_left.mp D.disjoint hxb hxe).elim
    · exact (Set.disjoint_left.mp D.disjoint hxe hxb).elim
    · rfl
  subst e
  refine ⟨rfl, ?_⟩
  apply annulus_pullback (D.include_embedding b) ⟨f, hf, h0, h1⟩
  intro g hg hg0 hg1
  rw [D.include_range]
  exact (annulus_in_side hM hJ hAC a D b b c d hc hd g hg hg0 hg1).trans subset_closure

end Topo.StandardSubsurfaceCurves
