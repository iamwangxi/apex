import Topo.LiftReverseAdjacencyStandardPairs

/-! Reverse adjacency by ordered-pair surface classification, a SINGLE MC
replacement, literal full-preimage transport, and dictionary injectivity. -/
noncomputable section
open Set Topology

namespace Topo.LiftReverseAdjacency
open SurfaceCurves GenusTwoCoverInputs MarkedSphere ClassicalInputs LiftForwardAdjacency

/-- Finite intersection already excludes an empty spectrum, whose infimum
is infinity.  No full GeneralPosition parameter is needed in this range. -/
theorem small_spectrum_nonempty (u t : GenusTwo.Vertex)
    (hi : GenusTwo.geometricIntersection u t ≤ 1) :
    (intersectionSpectrum u t).Nonempty := by
  by_contra hn
  have he : intersectionSpectrum u t = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
  have ht : GenusTwo.geometricIntersection u t = ⊤ := by simp [intersection, he]
  rw [ht] at hi
  simp at hi

theorem low_intersection_representatives (u t : GenusTwo.Vertex)
    (hi : GenusTwo.geometricIntersection u t ≤ 1) :
    ∃ c d : GenusTwo.Curve, classOf c = u ∧ classOf d = t ∧
      Transverse c.1 d.1 ∧ ((c.1 ∩ d.1).ncard = 0 ∨ (c.1 ∩ d.1).ncard = 1) := by
  obtain ⟨c, d, hc, hd, ht, hn⟩ := intersection_attained (small_spectrum_nonempty u t hi)
  have hle : (c.1 ∩ d.1).ncard ≤ 1 := by
    change intersection u t ≤ 1 at hi
    rw [hn] at hi
    exact_mod_cast hi
  exact ⟨c, d, hc, hd, ht, by omega⟩

structure RealizedLiftPair (C : Cover) (u t : GenusTwo.Vertex) extends StandardPair C where
  class_c : classOf c = u
  class_d : classOf d = t

/-- The whole ordered pair descends through one marking-preserving sphere
homeomorphism.  Both upstairs curves use the same F chosen by ONE MC call. -/
theorem transport_standard_pair (C : Cover) (hMC : SymmetricMappingClasses)
    (S : StandardPair C) (c d : GenusTwo.Curve)
    (h : GenusTwo.Space ≃ₜ GenusTwo.Space)
    (hc : h '' S.c.1 = c.1) (hd : h '' S.d.1 = d.1) :
    Nonempty (RealizedLiftPair C (classOf c) (classOf d)) := by
  obtain ⟨F, hF, hFc, hFd⟩ := joint_symmetric_transport C hMC S.c S.d c d h hc hd
  obtain ⟨g, hmarks, hg⟩ := hF
  let G : MarkingHomeomorph := ⟨g, hmarks⟩
  let a := G.mapArc S.a S.nonloop_a
  let b := G.mapArc S.b S.nonloop_b
  let c' := S.c.mapHomeomorph F
  let d' := S.d.mapHomeomorph F
  refine ⟨⟨⟨a, b, G.mapArc_nonloop _ _, G.mapArc_nonloop _ _,
    G.mapArc_interiors_disjoint _ _ _ _ S.interiors,
    G.mapArc_endpoints_ne _ _ _ _ S.endpoints, c', d', ?_, ?_, ?_, ?_⟩, hFc, hFd⟩⟩
  · change F '' S.c.1 = C.p ⁻¹' (g '' S.a.1)
    rw [S.full_c, full_preimage_image C F G hg]
  · change F '' S.d.1 = C.p ⁻¹' (g '' S.b.1)
    rw [S.full_d, full_preimage_image C F G hg]
  · exact fun hh ↦ S.nonsep_c ((separates_image F S.c.1).mp hh)
  · exact fun hh ↦ S.nonsep_d ((separates_image F S.d.1).mp hh)

/-- Existence of internally disjoint, different-endpoint arcs over the
given two nonseparating classes.  No symmetric minimum-position hypothesis
is accepted: the pair is classified before the ONE MC adjustment. -/
theorem reverse_lift_pair (C : Cover) (hMC : SymmetricMappingClasses)
    (hDCC : DisjointPairCoordinates) (hOCC : CrossingPairCoordinates)
    (S : StandardPairs C) (u t : GenusTwo.Vertex)
    (hu : ¬ Separating u) (ht : ¬ Separating t) (hut : u ≠ t)
    (hi : GenusTwo.geometricIntersection u t ≤ 1) :
    Nonempty (RealizedLiftPair C u t) := by
  obtain ⟨c, d, hc, hd, htrans, hcount⟩ := low_intersection_representatives u t hi
  have hnc : ¬ Separates c.1 := by
    simpa only [← hc, separating_classOf] using hu
  have hnd : ¬ Separates d.1 := by
    simpa only [← hd, separating_classOf] using ht
  have hcd : classOf c ≠ classOf d := by simpa only [hc, hd] using hut
  rcases hcount with hzero | hone
  · have hdis : Disjoint c.1 d.1 := Set.disjoint_iff_inter_eq_empty.mpr
      ((Set.ncard_eq_zero htrans.1).mp hzero)
    obtain ⟨h, hhc, hhd⟩ := hDCC S.zero.c S.zero.d c d
      S.zero.nonsep_c S.zero.nonsep_d hnc hnd S.zero.distinct hcd S.zero.disjoint hdis
    simpa only [hc, hd] using transport_standard_pair C hMC S.zero.toStandardPair c d h hhc hhd
  · obtain ⟨h, hhc, hhd⟩ := hOCC S.one.c S.one.d c d
      S.one.nonsep_c S.one.nonsep_d hnc hnd S.one.transverse htrans S.one.count hone
    simpa only [hc, hd] using transport_standard_pair C hMC S.one.toStandardPair c d h hhc hhd

theorem related_nonseparating (C : Cover) (hlift : NonloopLiftObjects C)
    (v : GenusTwoSphere.Vertex) (u : GenusTwo.Vertex)
    (hv : LiftRelation C v.1.1 u) : ¬ Separating u := by
  obtain ⟨a, c, ha, hc, hcu⟩ := hv
  have hna : ¬ a.Loop := by
    change ¬ (ArcClass.mk a).Loop
    rw [ha]
    exact v.2
  obtain ⟨d, hd, hn⟩ := hlift a hna
  have hcd : c = d := Subtype.ext (hc.trans hd.symm)
  rw [← hcu, separating_classOf, hcd]
  exact hn

theorem reverse_class_adjacency_from_standards (C : Cover)
    (hinj : LiftClassInjective C) (hMC : SymmetricMappingClasses)
    (hDCC : DisjointPairCoordinates) (hOCC : CrossingPairCoordinates)
    (S : StandardPairs C) (v w : GenusTwoSphere.Vertex) (u t : GenusTwo.Vertex)
    (hv : LiftRelation C v.1.1 u) (hw : LiftRelation C w.1.1 t)
    (hu : ¬ Separating u) (ht : ¬ Separating t) (hut : u ≠ t)
    (hi : GenusTwo.geometricIntersection u t ≤ 1) : GenusTwoSphere.Adjacent v w := by
  obtain ⟨R⟩ := reverse_lift_pair C hMC hDCC hOCC S u t hu ht hut hi
  let va := vertexOfLift C R.a R.nonloop_a R.c R.full_c R.nonsep_c
  let vb := vertexOfLift C R.b R.nonloop_b R.d R.full_d R.nonsep_d
  have hva : LiftRelation C va.1.1 u := ⟨R.a, R.c, rfl, R.full_c, R.class_c⟩
  have hvb : LiftRelation C vb.1.1 t := ⟨R.b, R.d, rfl, R.full_d, R.class_d⟩
  have ha : va = v := hinj va v u hva hv
  have hb : vb = w := hinj vb w t hvb hw
  let ea : EssentialArc := ⟨R.a, essential_of_nonseparating_preimage C R.a R.c R.full_c R.nonsep_c⟩
  let eb : EssentialArc := ⟨R.b, essential_of_nonseparating_preimage C R.b R.d R.full_d R.nonsep_d⟩
  have hea : MarkedSphere.classOf ea = v.1 := congrArg Subtype.val ha
  have heb : MarkedSphere.classOf eb = w.1 := congrArg Subtype.val hb
  refine ⟨⟨ea, eb, hea, heb, R.interiors⟩, ?_⟩
  rw [← hea, ← heb]
  exact R.endpoints

/-- LiftReverseAdjacency's final reverse implication.  hlift and hinj are the separate BranchedArcDictionary
outputs.  DCC/OCC are the only NEW classical parameters; their independent
closed-surface truth argument is explicitly recorded in the dependency ledger -/
theorem reverse_class_adjacency (C : Cover) (hlift : NonloopLiftObjects C)
    (hinj : LiftClassInjective C) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hl : UnbranchedHomotopyLifting)
    (hMC : SymmetricMappingClasses) (hDCC : DisjointPairCoordinates)
    (hOCC : CrossingPairCoordinates)
    (v w : GenusTwoSphere.Vertex) (u t : GenusTwo.Vertex)
    (hv : LiftRelation C v.1.1 u) (hw : LiftRelation C w.1.1 t)
    (hut : u ≠ t) (hi : GenusTwo.geometricIntersection u t ≤ 1) :
    GenusTwoSphere.Adjacent v w :=
  reverse_class_adjacency_from_standards C hinj hMC hDCC hOCC
    (standardPairs C hlift hinj hcompat hT hl) v w u t hv hw
    (related_nonseparating C hlift v u hv) (related_nonseparating C hlift w t hw) hut hi

theorem class_adjacency_iff (C : Cover) (hlift : NonloopLiftObjects C)
    (hinj : LiftClassInjective C) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hl : UnbranchedHomotopyLifting)
    (hMC : SymmetricMappingClasses) (hDCC : DisjointPairCoordinates)
    (hOCC : CrossingPairCoordinates)
    (v w : GenusTwoSphere.Vertex) (u t : GenusTwo.Vertex)
    (hv : LiftRelation C v.1.1 u) (hw : LiftRelation C w.1.1 t) (hut : u ≠ t) :
    GenusTwo.geometricIntersection u t ≤ 1 ↔ GenusTwoSphere.Adjacent v w :=
  ⟨reverse_class_adjacency C hlift hinj hcompat hT hl hMC hDCC hOCC v w u t hv hw hut,
    forward_class_adjacency C hcompat hT hl v w u t hv hw⟩

end Topo.LiftReverseAdjacency
