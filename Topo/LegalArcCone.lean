import Topo.LegalArcBudget

/-! Real Cone using the completed RealRibbonLegality Budget and the existing ConditionalCurveContractibility geometry. -/
noncomputable section
open Set Topology
namespace Topo.CurveComplexContractibility
open MarkedSphere ClassicalInputs RealRibbon DiskArc DiskArc.JordanDiskCharts.Patch ConditionalCurveContractibility
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) legalConeEdgeDecidableEq (s : Finset Vertex) :
    DecidableEq (Budget.LocalEdge s) := fun a b ↦ Classical.propDecidable (a = b)

/-- Real Cone: the model, good face, Jordan disk, local chart, representatives,
flagness and cone vertex are all constructed in the proof. -/
theorem real_coneHypothesis
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4ls : BasedLoopIsotopySplit)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators) : badFiltration.ConeHypothesis := by
  intro p L
  let S := L.1
  let D0 := legalFaceData c1 c1r c3 c1e c2a c4i c4ls S.1 S.2.1
  let D := D0.toFaceData
  have hn : S.1.Nonempty := by
    apply Finset.card_pos.mp
    have hc := L.2
    change S.1.card = p + 1 at hc
    omega
  have hpure := D.pureBad S.2.2
  obtain ⟨r, hr⟩ := D0.budget c1 c1r c3 c1e c2a hn S.2.2
  obtain ⟨f, rfl⟩ := D.certificate.model.face_classification hr.1
  obtain ⟨P, hP⟩ := D.good_patch c1 c1r c3 c1e c2a hpure f hr
  have hint := D.certificate.good_face_closure_interior c1 c1r c3 c1e c2a D.flat hr
  rw [D.face_realize] at hint
  let C := P.chart c2b c4m c4d c5e
  let := C.boundary_nonempty
  let v₀ := C.apexVertex
  have hv₀ : InteriorRepresentative c2b (closure (D.certificate.face f)) v₀ := C.lemma106.1
  have hgood₀ : {v₀} ∈ (badFiltration.goodLink S).faces := by
    obtain ⟨x, q, a, hi, hclass⟩ := hv₀
    rw [← hclass]
    exact D.segment_admissible c1 c5g c5c c5s c2b S rfl f a hint hi
  refine ⟨v₀, ?_⟩
  apply (badFiltration.goodLink S).coneVertex_of_flag
    (goodLink_flagDisk c1 c5g c5c c5s S) hgood₀
  intro v hv hne
  obtain ⟨a, g, ha, hag⟩ := D.located_rep c1 c5g c5c c5s S rfl v hv
  have hlink := ((mem_goodLink_iff_X c1 c5g c5c c5s S {v}).mp hv).2 v (by simp)
  have hnl : ¬ a.1.Loop := by
    simpa only [← ha, classOf_loop] using hlink.2.1
  by_cases hgf : g = f
  · subst g
    obtain ⟨x, q, b, hb⟩ := D.located_segment c2b f hint a hnl hag
    have hvb : {b.vertex c2b} ∈ (badFiltration.goodLink S).faces := by rwa [hb, ha]
    have hi := D.located_clean_interior c1 c1r c3 c1e c2a c2b c5g c5c c5s
      S rfl hpure f hr b hvb
    have hrep : InteriorRepresentative c2b (closure (D.certificate.face f)) v :=
      ⟨x, q, b, hi, hb.trans ha⟩
    obtain ⟨z, hz⟩ := C.covers v hrep
    have hnz : z ≠ apex C.kind := fun he ↦ hne (hz.symm.trans (congrArg C.classMap he))
    have hcomp := apex_compatible C.kind z hnz
    have hdis := C.certificate_sound (apex C.kind) z hcomp
    have hends := C.certificate_ends (apex C.kind) z hcomp
    rw [hz] at hdis hends
    convert link_edge c1 c5g c5c c5s S hgood₀ hv hdis hends using 1; ext w; simp
  · obtain ⟨x, q, b, hi, hb⟩ := hv₀
    have hdis : InteriorDisjoint v₀ v := by
      refine ⟨b.essentialArc c2b, a, hb, ha, Set.disjoint_left.mpr ?_⟩
      rintro z ⟨⟨t, rfl⟩, hm⟩ hz
      have h0 : t ≠ 0 := fun ht ↦ hm (by rw [ht, b.source]; exact Set.mem_range_self x)
      have h1 : t ≠ 1 := fun ht ↦ hm (by rw [ht, b.target]; exact Set.mem_range_self q)
      have hf : b.curve t ∈ D.certificate.face f :=
        Eq.mp (congrArg (fun U : Set Space ↦ b.curve t ∈ U) hint) (b.inside t h0 h1)
      exact Set.disjoint_left.mp (D.certificate.faces_disjoint f g (Ne.symm hgf)) hf (hag hz)
    have hends : v₀.ends ≠ v.ends := by
      intro he
      obtain ⟨i, hiv, hip⟩ := C.lemma106.2.1
      have hif : mark i ∈ D.certificate.face f := (D.inside_face f i).mp (hP ▸ hip)
      have hie : mark i ∈ a.1.1 := by
        apply (mem_endpoints _ i).mp
        change i ∈ a.1.ends
        rw [← classOf_ends, ha, ← he]
        exact hiv
      have hcl := ((segment_subset_closure_interior a.1 hnl).trans (closure_mono hag)) hie
      exact hgf (D.face_closure_unique hcl hif)
    convert link_edge c1 c5g c5c c5s S hgood₀ hv hdis hends using 1; ext w; simp

end Topo.CurveComplexContractibility
