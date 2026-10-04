import Topo.RealArcBudget

/-! Assemble the actual cone by localization in the chosen original graph.
The local core and its adjacency are supplied by the constructed JordanDiskCharts chart. -/
noncomputable section
open Set Topology Classical
namespace Topo.ConditionalCurveContractibility
open MarkedSphere ClassicalInputs RealRibbon DiskArc DiskArc.JordanDiskCharts.Patch
attribute [local instance] Classical.propDecidable
local instance (priority := 2000) coneEdgeDecidableEq (s : Finset Vertex) :
    DecidableEq (Budget.LocalEdge s) := fun a b ↦ Classical.propDecidable (a = b)

theorem segment_subset_closure_interior (a : MarkedSphere.Arc) (hl : ¬ a.Loop) :
    a.1 ⊆ closure a.interior := by
  obtain ⟨w⟩ := a.nonloop_iff_segment.mp hl
  change a.1 ⊆ closure (a.1 \ marks)
  rw [← w.interior_image]
  calc
    a.1 = Set.range w.param := w.image.symm
    _ ⊆ closure (w.param '' Set.Ioo (0 : unitInterval) 1) := by
      have h := image_closure_subset_closure_image w.continuous
        (s := Set.Ioo (0 : unitInterval) 1)
      rw [closure_Ioo (show (0 : unitInterval) ≠ 1 by norm_num)] at h
      have hu : Set.Icc (0 : unitInterval) 1 = Set.univ := by
        ext t
        simp only [Set.mem_Icc, Set.mem_univ, iff_true]
        exact ⟨(show (0 : unitInterval) ≤ t from t.2.1), (show t ≤ (1 : unitInterval) from t.2.2)⟩
      simpa only [hu, Set.image_univ] using h

namespace FaceData
variable {s : Finset Vertex} (D : FaceData s)

theorem face_realize (f : Fin D.certificate.faceCount) :
    D.certificate.realize (D.certificate.model.faceAtoms f) = D.certificate.face f := by
  have h := D.certificate.fullDictionary_realize (D.certificate.complement.fullRegionEquiv f)
  rw [D.certificate.fullDictionary_face] at h
  convert h.symm using 1
  congr 1
  change D.certificate.model.faceAtoms f = _
  change D.certificate.model.faceAtoms f =
    @Budget.Map.faceAtoms (Budget.LocalEdge s) (Fin D.certificate.faceCount) _ _
      (fun a b ↦ Classical.propDecidable (a = b)) D.certificate.complement.ribbon f
  unfold Certificate.model
  ext a
  cases a <;> simp [Budget.Map.faceAtoms]

theorem inside_face (f : Fin D.certificate.faceCount) (q : Mark) :
    q ∈ Budget.Map.inside (D.certificate.model.faceAtoms f) ↔
      mark q ∈ D.certificate.face f := by
  rw [← D.certificate.realize_marks, D.face_realize]

theorem face_closure_unique {f g : Fin D.certificate.faceCount} {x : Space}
    (hx : x ∈ closure (D.certificate.face f)) (hg : x ∈ D.certificate.face g) : f = g := by
  by_contra hn
  exact (closure_minimal (D.certificate.faces_disjoint f g hn).subset_compl_right
    (D.certificate.face_open g).isClosed_compl) hx hg

theorem located_rep (c1 : RelativeTameness) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (S : badFiltration.GoodFace) (he : S.1 = s)
    (v : Vertex) (hv : {v} ∈ (badFiltration.goodLink S).faces) :
    ∃ (a : EssentialArc) (f : Fin D.certificate.faceCount),
      classOf a = v ∧ a.1.interior ⊆ D.certificate.face f := by
  have hlink := ((mem_goodLink_iff_X c1 c5g c5c c5s S {v}).mp hv).2 v (by simp)
  have hd : ∀ e, Disjointable v.rep.1 (D.system.arc e) := by
    intro e
    let b : EssentialArc := ⟨D.system.arc e, D.essential e⟩
    have hb : classOf b = e.1 := Subtype.ext (D.classes e)
    exact disjointable_of_classes v.rep b v.rep_class hb
      (hlink.2.2.1 e.1 (he.symm ▸ e.2))
  obtain ⟨a, ha, had⟩ := D.system.disjoin_essential c1 c5g c5c c5s v.rep hd
  have hsub : a.1.interior ⊆ (retainedGraph D.system Finset.univ)ᶜ := by
    intro x hx hg
    rw [retainedGraph_eq_arcs] at hg
    obtain ⟨e, _, hxe⟩ := Set.mem_iUnion₂.mp hg
    exact Set.disjoint_left.mp (had e) hx ⟨hxe, hx.2⟩
  obtain ⟨x, hx⟩ := a.1.interior_connected.nonempty
  have hxc := hsub hx
  rw [← D.certificate.faces_cover] at hxc
  obtain ⟨f, hf⟩ := Set.mem_iUnion.mp hxc
  refine ⟨a, f, ha.trans v.rep_class, ?_⟩
  rw [← D.certificate.component f hf]
  exact a.1.interior_connected.isPreconnected.subset_connectedComponentIn hx hsub

theorem segment_admissible (c1 : RelativeTameness) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (c2b : ArcNonseparation) (S : badFiltration.GoodFace) (he : S.1 = s)
    (f : Fin D.certificate.faceCount) {p q : Mark}
    (a : Segment (closure (D.certificate.face f)) p q)
    (hint : interior (closure (D.certificate.face f)) = D.certificate.face f)
    (hi : mark p ∈ interior (closure (D.certificate.face f)) ∨
      mark q ∈ interior (closure (D.certificate.face f))) :
    {a.vertex c2b} ∈ (badFiltration.goodLink S).faces := by
  obtain ⟨i, hie, hif⟩ : ∃ i, i ∈ (a.vertex c2b).ends ∧
      mark i ∈ D.certificate.face f := by
    rcases hi with hp | hq
    · exact ⟨p, by simp, hint ▸ hp⟩
    · exact ⟨q, by simp, hint ▸ hq⟩
  have hiu : i ∉ D.certificate.model.used Finset.univ := by
    have hf := (D.inside_face f i).mpr hif
    rw [Budget.Map.inside_faceAtoms] at hf
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hf).1).2
  have hin (w : Vertex) (hw : w ∈ S.1) : i ∉ w.ends := by
    intro hiw
    exact hiu ((D.certificate.model.mem_used _ _).mpr
      ⟨⟨w, he ▸ hw⟩, Finset.mem_univ _, by simpa only [D.ends] using hiw⟩)
  have hl : ¬ (a.vertex c2b).Loop := by
    change (a.vertex c2b).ends.card ≠ 1
    rw [a.ends, Finset.card_pair a.distinct]
    omega
  have hd (w : Vertex) (hw : w ∈ S.1) : InteriorDisjoint (a.vertex c2b) w := by
    let e : Budget.LocalEdge s := ⟨w, he ▸ hw⟩
    refine ⟨a.essentialArc c2b, ⟨D.system.arc e, D.essential e⟩, rfl,
      Subtype.ext (D.classes e), Set.disjoint_left.mpr ?_⟩
    rintro x ⟨⟨t, rfl⟩, hm⟩ hx
    have h0 : t ≠ 0 := fun ht ↦ hm (by rw [ht, a.source]; exact Set.mem_range_self p)
    have h1 : t ≠ 1 := fun ht ↦ hm (by rw [ht, a.target]; exact Set.mem_range_self q)
    have hxf : a.curve t ∈ D.certificate.face f := by
      exact Eq.mp (congrArg (fun U : Set Space ↦ a.curve t ∈ U) hint) (a.inside t h0 h1)
    exact D.certificate.face_subset f hxf (by
      rw [retainedGraph_eq_arcs]; exact Set.mem_iUnion₂.mpr ⟨e, Finset.mem_univ _, hx.1⟩)
  apply (mem_goodLink_iff_X c1 c5g c5c c5s S _).mpr
  refine ⟨⟨by simpa using hl, by simp⟩, ?_⟩
  intro v hv
  have heq : v = a.vertex c2b := Finset.mem_singleton.mp hv
  subst v
  refine ⟨fun hv ↦ hin _ hv hie, hl, hd, ?_⟩
  intro w hw _ hends
  exact hin w hw (hends ▸ hie)


theorem good_boundary (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (hpure : D.certificate.model.PureBad)
    (f : Fin D.certificate.faceCount) (hf : D.certificate.model.GoodFace (D.certificate.model.faceAtoms f))
    (q : Mark) : mark q ∈ frontier (closure (D.certificate.face f)) ↔
      q ∈ D.certificate.model.X Finset.univ (D.certificate.model.faceAtoms f) := by
  have hcopy := hf
  obtain ⟨_, g, hg, hfree, _, _⟩ := hcopy
  have hj := D.certificate.good_face_closure_frontier c1 c1r c3 c1e c2a D.flat hf
  rw [D.face_realize] at hj
  rw [hj, ← D.face_realize, ← hg]
  rw [D.certificate.model.free_X hpure hfree]
  exact D.certificate.gap_boundary_mark_iff c1 c1r c3 c1e c2a D.flat g q

theorem good_patch (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (hpure : D.certificate.model.PureBad)
    (f : Fin D.certificate.faceCount) (hf : D.certificate.model.GoodFace (D.certificate.model.faceAtoms f)) :
    ∃ P : GoodPatch (closure (D.certificate.face f)),
      P.inside = Budget.Map.inside (D.certificate.model.faceAtoms f) := by
  have hint := D.certificate.good_face_closure_interior c1 c1r c3 c1e c2a D.flat hf
  rw [D.face_realize] at hint
  have hdisk : DiskPatch (closure (D.certificate.face f)) := by
    rw [← D.face_realize]
    exact D.certificate.goodFaceDiskPatch c1 c1r c3 c1e c2a D.flat hf
  have hn : ∃ x : Mark, mark x ∈ frontier (closure (D.certificate.face f)) := by
    have hcopy := hf
    obtain ⟨_, g, hg, hfree, _, _⟩ := hcopy
    obtain ⟨e, _, he, _⟩ := D.certificate.model.object_representative g.owner
    obtain ⟨x, hx⟩ := D.certificate.model.ends_nonempty e
    refine ⟨x, (D.good_boundary c1 c1r c3 c1e c2a hpure f hf x).mpr ?_⟩
    rw [← hg, D.certificate.model.free_X hpure hfree,
      D.certificate.model.gap_X (D.certificate.object_planarity c1 c1r c3 c1e c2a D.flat), he]
    exact hx
  have marks_eq : interior (closure (D.certificate.face f)) ∩ marks =
      mark '' (Budget.Map.inside (D.certificate.model.faceAtoms f) : Set Mark) := by
    ext x
    constructor
    · rintro ⟨hx, q, rfl⟩
      exact ⟨q, (D.inside_face f q).mpr (hint ▸ hx), rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hint.symm ▸ (D.inside_face f q).mp hq, Set.mem_range_self q⟩
  rcases hf.2 with ⟨_, _, _, _, hc⟩
  rcases hc with hc | hc
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc
    refine ⟨.one ⟨hdisk, q, ?_, hn⟩, ?_⟩
    · simpa only [hq, Finset.coe_singleton, Set.image_singleton] using marks_eq
    · exact hq.symm
  · obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp hc
    let label : Bool → Mark := fun i ↦ if i then q else p
    have hinj : Function.Injective label := by
      intro i j hij
      cases i <;> cases j <;> simp_all [label]
    refine ⟨.two ⟨hdisk, label, hinj, ?_, hn⟩, ?_⟩
    · simpa only [he, Finset.coe_pair, Set.image_pair, label, Bool.false_eq_true,
        ite_false, ite_true] using marks_eq
    · exact he.symm

theorem located_segment (c2b : ArcNonseparation)
    (f : Fin D.certificate.faceCount)
    (hint : interior (closure (D.certificate.face f)) = D.certificate.face f)
    (a : EssentialArc) (hl : ¬ a.1.Loop) (ha : a.1.interior ⊆ D.certificate.face f) :
    ∃ (p q : Mark) (b : Segment (closure (D.certificate.face f)) p q),
      b.vertex c2b = classOf a := by
  obtain ⟨w⟩ := a.1.nonloop_iff_segment.mp hl
  have hcl : a.1.1 ⊆ closure (D.certificate.face f) :=
    (segment_subset_closure_interior a.1 hl).trans (closure_mono ha)
  let b : Segment (closure (D.certificate.face f)) w.first w.last := {
    curve := ⟨w.param, w.continuous⟩
    injective := w.injective
    distinct := w.distinct
    source := w.start
    target := w.finish
    contained := fun t ↦ hcl (Eq.mp (congrArg (fun U : Set Space ↦ w.param t ∈ U) w.image) (Set.mem_range_self t))
    inside := fun t h0 h1 ↦ Eq.mpr
      (congrArg (fun U : Set Space ↦ w.param t ∈ U) hint)
      (ha ⟨Eq.mp (congrArg (fun U : Set Space ↦ w.param t ∈ U) w.image) (Set.mem_range_self t), w.avoids t h0 h1⟩)
    avoids := w.avoids }
  refine ⟨w.first, w.last, b, ?_⟩
  apply (classOf_eq_iff _ _).mpr
  change AmbientIsotopic marks (Set.range w.param) a.1.1
  rw [w.image]
  exact AmbientIsotopic.refl _ _

theorem located_clean_interior (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c5g : GraphGeneralPosition) (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (S : badFiltration.GoodFace) (he : S.1 = s)
    (hpure : D.certificate.model.PureBad) (f : Fin D.certificate.faceCount)
    (hf : D.certificate.model.GoodFace (D.certificate.model.faceAtoms f))
    {p q : Mark} (b : Segment (closure (D.certificate.face f)) p q)
    (hb : {b.vertex c2b} ∈ (badFiltration.goodLink S).faces) :
    mark p ∈ interior (closure (D.certificate.face f)) ∨
      mark q ∈ interior (closure (D.certificate.face f)) := by
  by_cases hp : mark p ∈ interior (closure (D.certificate.face f))
  · exact Or.inl hp
  by_cases hq : mark q ∈ interior (closure (D.certificate.face f))
  · exact Or.inr hq
  have hpf := boundary_of_mem_not_inside b.source_mem hp
  have hqf := boundary_of_mem_not_inside b.target_mem hq
  have hclean := hf.2.choose_spec.2.2.1
  have hpair := hclean p ((D.good_boundary c1 c1r c3 c1e c2a hpure f hf p).mp hpf)
    q ((D.good_boundary c1 c1r c3 c1e c2a hpure f hf q).mp hqf) b.distinct
  obtain ⟨e, hee, hend⟩ := Finset.mem_image.mp hpair
  have hn : ¬ D.certificate.model.Loop e := (Finset.mem_filter.mp hee).2.1
  have hl := ((mem_goodLink_iff_X c1 c5g c5c c5s S _).mp hb).2 (b.vertex c2b) (by simp)
  exact False.elim (hl.2.2.2 e.1 (he.symm ▸ e.2) ((D.loop e).not.mp hn)
    (by rw [b.ends, ← D.ends]; exact hend.symm))

end FaceData

theorem link_edge (c1 : RelativeTameness) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (S : badFiltration.GoodFace) {a b : Vertex}
    (ha : {a} ∈ (badFiltration.goodLink S).faces)
    (hb : {b} ∈ (badFiltration.goodLink S).faces)
    (hd : InteriorDisjoint a b) (he : a.ends ≠ b.ends) :
    {a, b} ∈ (badFiltration.goodLink S).faces := by
  have hA := (mem_goodLink_iff_X c1 c5g c5c c5s S {a}).mp ha
  have hB := (mem_goodLink_iff_X c1 c5g c5c c5s S {b}).mp hb
  apply (mem_goodLink_iff_X c1 c5g c5c c5s S _).mpr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hA.1.1 v (by simp)
    · exact Finset.mem_singleton.mp hv ▸ hB.1.1 b (by simp)
  · intro v hv w hw hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact False.elim (hn rfl)
    · exact ⟨hd, he⟩
    · exact ⟨hd.symm, Ne.symm he⟩
    · exact False.elim (hn rfl)
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hA.2 v (by simp)
    · exact Finset.mem_singleton.mp hv ▸ hB.2 b (by simp)

/-- Real Cone: the model, good face, Jordan disk, local chart, representatives,
flagness and cone vertex are all constructed in the proof. -/
theorem real_coneHypothesis
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (fill : SameBaseLoopFillings) : badFiltration.ConeHypothesis := by
  intro p L
  let S := L.1
  let D := faceData c1 c1r c3 c1e S.1 S.2.1
  have hn : S.1.Nonempty := by
    apply Finset.card_pos.mp
    have hc := L.2
    change S.1.card = p + 1 at hc
    omega
  have hpure := D.pureBad S.2.2
  obtain ⟨r, hr⟩ := D.budget c1 c1r c3 c1e c2a c4i c4l fill hn S.2.2
  obtain ⟨f, rfl⟩ := D.certificate.model.face_classification hr.1
  obtain ⟨P, hP⟩ := D.good_patch c1 c1r c3 c1e c2a hpure f hr
  have hint := D.certificate.good_face_closure_interior c1 c1r c3 c1e c2a D.flat hr
  rw [D.face_realize] at hint
  let C := P.chart c2b c4m c4d c5e
  letI := C.boundary_nonempty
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
    convert link_edge c1 c5g c5c c5s S hgood₀ hv hdis hends using 1 <;> ext w <;> simp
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
    convert link_edge c1 c5g c5c c5s S hgood₀ hv hdis hends using 1 <;> ext w <;> simp

end Topo.ConditionalCurveContractibility
