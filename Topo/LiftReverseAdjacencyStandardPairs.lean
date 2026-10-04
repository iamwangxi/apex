import Topo.LiftReverseAdjacencyCoverTransport
import Topo.LiftForwardAdjacencyExamples

/-! Standard pairs are constructed from actual lift objects, the existing
LiftForwardAdjacency normalization, and dictionary injectivity.  Their existence is not a new
classical input containing a reverse-adjacency conclusion. -/
noncomputable section
open Set Topology

namespace Topo.LiftReverseAdjacency
open MarkedSphere ClassicalInputs GenusTwoCoverInputs SurfaceCurves LiftForwardAdjacency

def vertexOfLift (C : Cover) (a : Arc) (hna : ¬ a.Loop)
    (c : GenusTwo.Curve) (hc : c.1 = C.p ⁻¹' a.1) (hn : ¬ Separates c.1) :
    GenusTwoSphere.Vertex :=
  ⟨⟨ArcClass.mk a, essential_of_nonseparating_preimage C a c hc hn⟩, hna⟩

theorem relation_vertexOfLift (C : Cover) (a : Arc) (hna : ¬ a.Loop)
    (c : GenusTwo.Curve) (hc : c.1 = C.p ⁻¹' a.1) (hn : ¬ Separates c.1) :
    LiftRelation C (vertexOfLift C a hna c hc hn).1.1 (classOf c) :=
  ⟨a, c, rfl, hc, rfl⟩

theorem lift_classes_distinct (C : Cover) (hinj : LiftClassInjective C)
    (a b : Arc) (hna : ¬ a.Loop) (hnb : ¬ b.Loop) (he : a.ends ≠ b.ends)
    (c d : GenusTwo.Curve) (hc : c.1 = C.p ⁻¹' a.1) (hd : d.1 = C.p ⁻¹' b.1)
    (hnc : ¬ Separates c.1) (hnd : ¬ Separates d.1) : classOf c ≠ classOf d := by
  intro hh
  have hv := relation_vertexOfLift C a hna c hc hnc
  have hw := relation_vertexOfLift C b hnb d hd hnd
  rw [← hh] at hw
  have heq := hinj _ _ _ hv hw
  exact he (congrArg (fun v : GenusTwoSphere.Vertex ↦ v.1.ends) heq)

/-- A pair with literal full-preimage carriers and actual essential circles. -/
structure StandardPair (C : Cover) where
  a : Arc
  b : Arc
  nonloop_a : ¬ a.Loop
  nonloop_b : ¬ b.Loop
  interiors : Disjoint a.interior b.interior
  endpoints : a.ends ≠ b.ends
  c : GenusTwo.Curve
  d : GenusTwo.Curve
  full_c : c.1 = C.p ⁻¹' a.1
  full_d : d.1 = C.p ⁻¹' b.1
  nonsep_c : ¬ Separates c.1
  nonsep_d : ¬ Separates d.1

structure ZeroStandard (C : Cover) extends StandardPair C where
  disjoint : Disjoint c.1 d.1
  distinct : classOf c ≠ classOf d
  no_shared : Disjoint a.ends b.ends

structure OneStandard (C : Cover) extends StandardPair C where
  transverse : Transverse c.1 d.1
  count : (c.1 ∩ d.1).ncard = 1
  shared : ∃ k : Mark, a.1 ∩ b.1 = {mark k}

structure StandardPairs (C : Cover) where
  zero : ZeroStandard C
  one : OneStandard C

/-- The opposite octahedral edge joins labels 3 and 4. -/
def oppositeQuarter : Arc :=
  ⟨sphereSymmetry 3 '' Set.range quarterParam,
    Or.inl ⟨symmetrySegment 3 quarterWitness⟩⟩

theorem quarter_coordinate_sum (t : unitInterval) :
    (quarterParam t).1 0 + (quarterParam t).1 1 = ‖quarterVector t‖⁻¹ := by
  simp only [quarterParam, PiLp.smul_apply, smul_eq_mul,
    quarterVector_coord0, quarterVector_coord1]
  ring

theorem antipodal_coordinate (t : unitInterval) (i : Fin 3) :
    (sphereSymmetry 3 (quarterParam t)).1 i = -(quarterParam t).1 i := by
  change linearSymmetry 3 (quarterParam t).1 i = _
  rw [linearSymmetry_apply]
  simp [sign, axis]

theorem opposite_pair_disjoint : Disjoint quarterArc.1 oppositeQuarter.1 := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s, rfl⟩ ⟨y, ⟨t, rfl⟩, he⟩
  have hh := congrArg (fun x : MarkedSphere.Space ↦ x.1 0 + x.1 1) he
  rw [antipodal_coordinate, antipodal_coordinate] at hh
  have hs := quarter_coordinate_sum s
  have ht := quarter_coordinate_sum t
  have hsp : 0 < ‖quarterVector s‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (quarterVector_nonzero s))
  have htp : 0 < ‖quarterVector t‖⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (quarterVector_nonzero t))
  linarith

theorem opposite_pair_no_shared : Disjoint quarterArc.ends oppositeQuarter.ends := by
  change Disjoint (endpoints (Set.range quarterParam))
    (endpoints (sphereSymmetry 3 '' Set.range quarterParam))
  rw [quarterWitness.endpoints, (symmetrySegment 3 quarterWitness).endpoints]
  norm_num [quarterWitness, symmetrySegment, LiftForwardAdjacency.label]

theorem opposite_pair_endpoints_ne : quarterArc.ends ≠ oppositeQuarter.ends := by
  intro he
  have hc : quarterArc.ends.card = 2 := by
    change (endpoints (Set.range quarterParam)).card = 2
    rw [quarterWitness.endpoints, Finset.card_pair quarterWitness.distinct]
  have hh := opposite_pair_no_shared
  rw [he] at hh hc
  have hempty : oppositeQuarter.ends = ∅ := disjoint_self.mp hh
  rw [hempty] at hc
  simp at hc

theorem zeroStandard_exists (C : Cover) (hlift : NonloopLiftObjects C)
    (hinj : LiftClassInjective C) : Nonempty (ZeroStandard C) := by
  have hna := quarterArc.nonloop_iff_segment.mpr ⟨quarterWitness⟩
  have hnb := oppositeQuarter.nonloop_iff_segment.mpr ⟨symmetrySegment 3 quarterWitness⟩
  obtain ⟨c, hc, hnc⟩ := hlift quarterArc hna
  obtain ⟨d, hd, hnd⟩ := hlift oppositeQuarter hnb
  have hdis : Disjoint quarterArc.interior oppositeQuarter.interior :=
    opposite_pair_disjoint.mono Set.sdiff_subset Set.sdiff_subset
  refine ⟨⟨⟨quarterArc, oppositeQuarter, hna, hnb, hdis, opposite_pair_endpoints_ne,
    c, d, hc, hd, hnc, hnd⟩, ?_, ?_, opposite_pair_no_shared⟩⟩
  · rw [hc, hd]
    exact forward_no_shared_disjoint C _ _ hdis opposite_pair_no_shared
  · exact lift_classes_distinct C hinj _ _ hna hnb opposite_pair_endpoints_ne
      c d hc hd hnc hnd

theorem oneStandard_exists (C : Cover) (hlift : NonloopLiftObjects C)
    (hcompat : C.ConeCompatible) (hT : RelativeTameness)
    (hl : UnbranchedHomotopyLifting) : Nonempty (OneStandard C) := by
  have hna := terminal_pair_nonloop.1
  have hnb := terminal_pair_nonloop.2
  obtain ⟨c, hc, hnc⟩ := hlift quarterArc hna
  obtain ⟨d, hd, hnd⟩ := hlift secondQuarter hnb
  obtain ⟨H, K, w, hw, hfull, ht⟩ := forward_shared_representatives C hcompat hT
    quarterArc secondQuarter hna hnb terminal_pair_disjoint_interiors terminal_pair_intersection
  let a := quarterArc.map (isotopySlice H 1)
  let b := secondQuarter.map (isotopySlice K 1)
  let c' := c.mapHomeomorph ((C.liftIsotopy hl H).slice 1)
  let d' := d.mapHomeomorph ((C.liftIsotopy hl K).slice 1)
  change (C.p ⁻¹' a.1 ∩ C.p ⁻¹' b.1) = {w} at hfull
  change Transverse (C.p ⁻¹' a.1) (C.p ⁻¹' b.1) at ht
  have hc' : c'.1 = C.p ⁻¹' a.1 := by
    change (C.liftIsotopy hl H).slice 1 '' c.1 = _
    rw [hc, C.liftIsotopy_image_preimage]
    rfl
  have hd' : d'.1 = C.p ⁻¹' b.1 := by
    change (C.liftIsotopy hl K).slice 1 '' d.1 = _
    rw [hd, C.liftIsotopy_image_preimage]
    rfl
  have hi : a.1 ∩ b.1 = {mark 1} := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := C.surjective x
      have hxy : y ∈ C.p ⁻¹' a.1 ∩ C.p ⁻¹' b.1 := by
        change C.p y ∈ a.1 ∩ b.1
        rw [hy]
        exact hx
      rw [hfull] at hxy
      have hyw : y = w := hxy
      exact hy.symm.trans (by rw [hyw]; exact hw)
    · intro hx
      have hx' : x = mark 1 := hx
      subst x
      have hm : w ∈ C.p ⁻¹' a.1 ∩ C.p ⁻¹' b.1 := by rw [hfull]; exact rfl
      change C.p w ∈ a.1 ∩ b.1 at hm
      rw [hw] at hm
      exact hm
  have hna' : ¬ a.Loop := fun hh ↦ hna ((quarterArc.map_loop _).mp hh)
  have hnb' : ¬ b.Loop := fun hh ↦ hnb ((secondQuarter.map_loop _).mp hh)
  have hnc' : ¬ Separates c'.1 := fun hh ↦
    hnc ((separates_image _ c.1).mp hh)
  have hnd' : ¬ Separates d'.1 := fun hh ↦
    hnd ((separates_image _ d.1).mp hh)
  refine ⟨⟨⟨a, b, hna', hnb', ?_, ?_, c', d', hc', hd', hnc', hnd'⟩,
    ?_, ?_, ⟨1, hi⟩⟩⟩
  · apply (interiors_disjoint_iff a b).mpr
    rw [hi]
    exact Set.singleton_subset_iff.mpr ⟨1, rfl⟩
  · change (quarterArc.map _).ends ≠ (secondQuarter.map _).ends
    rw [Arc.map_ends, Arc.map_ends]
    exact terminal_pair_distinct_endpoints
  · rw [hc', hd']; exact ht
  · rw [hc', hd', hfull, Set.ncard_singleton]

def standardPairs (C : Cover) (hlift : NonloopLiftObjects C)
    (hinj : LiftClassInjective C) (hcompat : C.ConeCompatible)
    (hT : RelativeTameness) (hl : UnbranchedHomotopyLifting) : StandardPairs C :=
  ⟨Classical.choice (zeroStandard_exists C hlift hinj),
    Classical.choice (oneStandard_exists C hlift hcompat hT hl)⟩

end Topo.LiftReverseAdjacency
