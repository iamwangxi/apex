import Topo.OneMarkedJordanDisk

noncomputable section
open Set Topology Classical

namespace Topo.DiskArc.JordanDiskCharts.Patch
open Topo.DiskArc.Patch
open MarkedSphere ClassicalInputs Geometry JordanDiskCharts

structure TwoPatch (D : Set Space) where
  patch : DiskPatch D
  q : Bool → Mark
  q_injective : Function.Injective q
  inside_marks : interior D ∩ marks = {mark (q false), mark (q true)}
  boundary_nonempty : ∃ x : Mark, mark x ∈ frontier D

variable {D : Set Space}
abbrev TwoPatch.Boundary (P : TwoPatch D) := {x : Mark // mark x ∈ frontier D}

instance (P : TwoPatch D) : Nonempty P.Boundary := by
  obtain ⟨x, hx⟩ := P.boundary_nonempty
  exact ⟨⟨x, hx⟩⟩

theorem TwoPatch.exact (P : TwoPatch D) (i : Bool) :
    TwoEndpointInteriorMarks D (P.q (!i)) (P.q i) := by
  cases i
  · exact P.inside_marks.trans (Set.pair_comm _ _)
  · exact P.inside_marks

theorem TwoPatch.q_inside (P : TwoPatch D) (i : Bool) : mark (P.q i) ∈ interior D := by
  have h : mark (P.q i) ∈ interior D ∩ marks := by
    rw [P.inside_marks]
    cases i <;> simp
  exact h.1

theorem TwoPatch.q_ne (P : TwoPatch D) (i : Bool) : P.q (!i) ≠ P.q i := by
  intro he
  have hi := P.q_injective he
  cases i <;> cases hi

theorem TwoPatch.boundary_ne (P : TwoPatch D) (x : P.Boundary) (i : Bool) :
    x.1 ≠ P.q i := by
  intro he
  exact Set.disjoint_left.mp disjoint_interior_frontier
    (he ▸ P.q_inside i) x.2

def TwoPatch.frame (P : TwoPatch D) (hC5e : DiskPointTransport)
    (x : P.Boundary) (i : Bool) : TwoFrame D x.1 (P.q i) (P.q (!i)) :=
  Classical.choice (twoFrame_exists hC5e P.patch _ _ _ x.2
    (P.q_inside i) (P.q_inside (!i)) (P.q_ne i).symm)

def TwoPatch.coreInFrame (P : TwoPatch D) (x : P.Boundary) (i : Bool)
    (f : TwoFrame D x.1 (P.q i) (P.q (!i))) : Segment D (P.q (!i)) (P.q i) := by
  let c := f.toCoordinates
  let γ := standardSimpleCore.path.toContinuousMap
  let a := c.map.comp γ
  have ha : Function.Injective a := c.injective.comp (fun s t he ↦
    standardSimpleCore.embedded.injective (congrArg Subtype.val he))
  have ha0 : a 0 = mark (P.q (!i)) := by
    change c.map (standardSimpleCore.path 0) = _
    rw [Path.source]
    exact f.other
  have ha1 : a 1 = mark (P.q i) := by
    change c.map (standardSimpleCore.path 1) = _
    rw [Path.target]
    exact f.target
  have hi (t : unitInterval) : a t ∈ interior D :=
    (c.inside _).mpr (standardSimpleCore.interior t)
  refine ⟨a, ha, P.q_ne i, ha0, ha1, fun _ ↦ (c.equiv _).2,
    fun t _ _ ↦ hi t, ?_⟩
  intro t ht0 ht1 hm
  have he : a t ∈ {mark (P.q (!i)), mark (P.q i)} :=
    P.exact i ▸ (show a t ∈ interior D ∩ marks from ⟨hi t, hm⟩)
  rcases he with he | he
  · exact ht0 (ha (he.trans ha0.symm))
  · exact ht1 (ha (he.trans ha1.symm))

def TwoPatch.spoke (P : TwoPatch D) (x : P.Boundary) (i : Bool)
    (f : TwoFrame D x.1 (P.q i) (P.q (!i))) (n : ℤ) : Segment D x.1 (P.q i) := by
  let c := f.toCoordinates
  let γ := puncturedToDisk.comp (standardSimpleSpoke n).path.toContinuousMap
  let a := c.map.comp γ
  have ha : Function.Injective a := c.injective.comp (fun s t he ↦
    (standardSimpleSpoke n).embedded.injective
      (congrArg (Subtype.val : ClosedDisk → ℂ) he))
  have ha0 : a 0 = mark x.1 := by
    change c.map (puncturedToDisk ((standardSimpleSpoke n).path 0)) = _
    rw [Path.source]
    exact f.start
  have ha1 : a 1 = mark (P.q i) := by
    change c.map (puncturedToDisk ((standardSimpleSpoke n).path 1)) = _
    rw [Path.target]
    exact f.target
  have hi (t : unitInterval) (ht : t ≠ 0) : a t ∈ interior D := by
    apply (c.inside _).mpr
    exact (standardSimpleSpoke n).interior t
      (lt_of_le_of_ne t.2.1 (fun he ↦ ht (Subtype.ext he.symm)))
  refine ⟨a, ha, P.boundary_ne x i, ha0, ha1, fun _ ↦ (c.equiv _).2,
    fun t ht _ ↦ hi t ht, ?_⟩
  intro t ht0 ht1 hm
  have he : a t ∈ {mark (P.q (!i)), mark (P.q i)} :=
    P.exact i ▸ (show a t ∈ interior D ∩ marks from ⟨hi t ht0, hm⟩)
  rcases he with he | he
  · have hz : γ t = discZero := c.injective (he.trans f.other.symm)
    exact ((standardSimpleSpoke n).path t).2.1 (congrArg Subtype.val hz)
  · exact ht1 (ha (he.trans ha1.symm))

def TwoPatch.pullSpoke (P : TwoPatch D) (x : P.Boundary) (i : Bool)
    (f : TwoFrame D x.1 (P.q i) (P.q (!i))) (a : Segment D x.1 (P.q i)) : SimpleSpoke := by
  let c := f.toCoordinates
  let γ := a.pull c
  have hn (t : unitInterval) : (γ t).1 ≠ 0 := by
    intro he
    have he' : γ t = discZero := Subtype.ext he
    have ha : a.curve t = mark (P.q (!i)) := by
      rw [← a.map_pull c t, he', f.other]
    exact a.ne_other_mark (P.boundary_ne x (!i)).symm (P.q_ne i) t ha
  let γ' : C(unitInterval, PuncturedDisk) :=
    ⟨fun t ↦ ⟨(γ t).1, hn t, by
      simpa only [ClosedDisk, Metric.mem_closedBall, dist_zero_right] using (γ t).2⟩,
      (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  refine ⟨⟨γ', ?_, ?_⟩, ?_, ?_⟩
  · apply Subtype.ext
    have he : γ 0 = discOne := c.injective (by
      rw [show c.map (γ 0) = a.curve 0 from a.map_pull c 0, a.source]; exact f.start.symm)
    exact congrArg (Subtype.val : ClosedDisk → ℂ) he
  · apply Subtype.ext
    have he : γ 1 = discQuarter := c.injective (by
      rw [show c.map (γ 1) = a.curve 1 from a.map_pull c 1, a.target]; exact f.target.symm)
    exact congrArg (Subtype.val : ClosedDisk → ℂ) he
  · apply Continuous.isClosedEmbedding
    · exact continuous_subtype_val.comp γ'.continuous
    · intro s t he
      exact a.pull_injective c (Subtype.ext he)
  · intro t ht
    by_cases ht1 : t = 1
    · subst t
      have he : γ 1 = discQuarter := c.injective (by
        rw [show c.map (γ 1) = a.curve 1 from a.map_pull c 1, a.target]; exact f.target.symm)
      change ‖(γ 1).1‖ < 1
      rw [he]
      norm_num [discQuarter, coreEnd, Complex.norm_def, Complex.normSq]
    · exact a.pull_inside c t (fun he ↦ by subst t; simp at ht) ht1

theorem TwoPatch.spoke_normalform (hC2b : ArcNonseparation)
    (hC4m : MixedEndpointIsotopy) (P : TwoPatch D) (x : P.Boundary) (i : Bool)
    (f : TwoFrame D x.1 (P.q i) (P.q (!i))) (a : Segment D x.1 (P.q i)) :
    ∃ n : ℤ, a.vertex hC2b = (P.spoke x i f n).vertex hC2b := by
  let w := P.pullSpoke x i f a
  obtain ⟨n, ⟨H⟩⟩ := puncturedDisk_path_normalform w.path
  let c := f.toCoordinates
  let H' := collarHomotopy H
  let G := c.map.comp (puncturedToDisk.comp H')
  apply Exists.intro n
  apply Segment.mixed_class_eq hC2b hC4m P.patch x.2 (P.q_inside i)
  refine ⟨G, ?_, ?_, ?_, ?_, fun s t ↦ (c.equiv _).2, ?_⟩
  · intro s
    change c.map (puncturedToDisk (H' (s, 0))) = a.curve s
    rw [collarHomotopy_zero]
    exact a.map_pull c s
  · intro s
    change c.map (puncturedToDisk (H' (s, 1))) = (P.spoke x i f n).curve s
    rw [collarHomotopy_one]
    rfl
  · intro t
    change c.map (puncturedToDisk (H' (0, t))) = a.curve 0
    rw [collarHomotopy_source, a.source]
    exact f.start
  · intro t
    change c.map (puncturedToDisk (H' (1, t))) = a.curve 1
    rw [collarHomotopy_target, a.target]
    exact f.target
  · intro s t hz
    by_cases hs : s = 0
    · subst s
      have he : G (0, t) = mark x.1 := by
        change c.map (puncturedToDisk (H' (0, t))) = mark x.1
        rw [collarHomotopy_source]
        exact f.start
      exact hz.2 (by simp [he, Segment.witness])
    · have hi : G (s, t) ∈ interior D := (c.inside _).mpr
        (collarHomotopy_inside (a := w) (b := standardSimpleSpoke n) H s t hs)
      have he : G (s, t) ∈ {mark (P.q (!i)), mark (P.q i)} :=
        P.exact i ▸ (show G (s, t) ∈ interior D ∩ marks from ⟨hi, hz.1⟩)
      rcases he with he | he
      · have he' : puncturedToDisk (H' (s, t)) = discZero :=
          c.injective (he.trans f.other.symm)
        exact (H' (s, t)).2.1 (congrArg Subtype.val he')
      · have he' := Set.mem_singleton_iff.mp he
        exact hz.2 (by simp [Segment.witness, he'])

def TwoPatch.coreSegment (P : TwoPatch D) (hC5e : DiskPointTransport) :
    Segment D (P.q false) (P.q true) :=
  P.coreInFrame (Classical.arbitrary P.Boundary) true
    (P.frame hC5e (Classical.arbitrary P.Boundary) true)

def TwoPatch.coreVertex (P : TwoPatch D) (hC2b : ArcNonseparation)
    (hC5e : DiskPointTransport) : Vertex := (P.coreSegment hC5e).vertex hC2b

theorem TwoPatch.core_uniform (hC2b : ArcNonseparation)
    (hC4d : DiskInteriorEndpointIsotopy) (hC5e : DiskPointTransport) (P : TwoPatch D)
    (x : P.Boundary) (i : Bool) (f : TwoFrame D x.1 (P.q i) (P.q (!i))) :
    (P.coreInFrame x i f).vertex hC2b = P.coreVertex hC2b hC5e := by
  cases i
  · rw [← Segment.reverse_vertex hC2b]
    exact core_class_unique hC2b hC4d P.patch (P.q_inside false) (P.q_inside true)
      (P.exact true) _ _
  · exact core_class_unique hC2b hC4d P.patch (P.q_inside false) (P.q_inside true)
      (P.exact true) _ _

theorem TwoPatch.core_spoke_sound (hC2b : ArcNonseparation)
    (hC4d : DiskInteriorEndpointIsotopy) (hC5e : DiskPointTransport) (P : TwoPatch D)
    (x : P.Boundary) (i : Bool) (n : ℤ) : InteriorDisjoint (P.coreVertex hC2b hC5e)
      ((P.spoke x i (P.frame hC5e x i) n).vertex hC2b) := by
  let f := P.frame hC5e x i
  refine ⟨(P.coreInFrame x i f).essentialArc hC2b, (P.spoke x i f n).essentialArc hC2b,
    P.core_uniform hC2b hC4d hC5e x i f, rfl, Set.disjoint_left.mpr ?_⟩
  rintro z ⟨⟨s, hs⟩, _⟩ ⟨⟨t, ht⟩, hm⟩
  have ht1 : t ≠ 1 := by
    intro he
    exact hm (by rw [← ht, he, (P.spoke x i f n).target]; exact Set.mem_range_self _)
  have he := f.toCoordinates.injective (hs.trans ht.symm)
  apply radialCore_spoke_disjoint n s t
    (lt_of_le_of_ne t.2.2 (fun he ↦ ht1 (Subtype.ext he)))
  exact congrArg Subtype.val he

def TwoPatch.classMap (hC2b : ArcNonseparation) (hC5e : DiskPointTransport)
    (P : TwoPatch D) : TwoArc P.Boundary → Vertex
  | .inner _ => P.coreVertex hC2b hC5e
  | .spoke x i g => (P.spoke x i (P.frame hC5e x i) (winding g)).vertex hC2b

/-- Actual representative coverage. A core representative is oriented from
q₀ to q₁; reversal has the same global class by `Segment.reverse_vertex`. -/
def TwoPatch.InFace (hC2b : ArcNonseparation) (P : TwoPatch D) (v : Vertex) : Prop :=
  (∃ a : Segment D (P.q false) (P.q true), a.vertex hC2b = v) ∨
    ∃ (x : P.Boundary) (i : Bool) (a : Segment D x.1 (P.q i)), a.vertex hC2b = v

theorem TwoPatch.covers (hC2b : ArcNonseparation) (hC4m : MixedEndpointIsotopy)
    (hC4d : DiskInteriorEndpointIsotopy) (hC5e : DiskPointTransport) (P : TwoPatch D)
    {v : Vertex} (hv : P.InFace hC2b v) :
    ∃ a : TwoArc P.Boundary, P.classMap hC2b hC5e a = v := by
  rcases hv with ⟨a, rfl⟩ | ⟨x, i, a, rfl⟩
  · refine ⟨core, ?_⟩
    exact core_class_unique hC2b hC4d P.patch (P.q_inside false) (P.q_inside true)
      (P.exact true) _ _
  · obtain ⟨n, hn⟩ := P.spoke_normalform hC2b hC4m x i (P.frame hC5e x i) a
    refine ⟨.spoke x i (turn n), ?_⟩
    simpa [classMap] using hn.symm

theorem TwoPatch.certificate_sound (hC2b : ArcNonseparation)
    (hC4d : DiskInteriorEndpointIsotopy) (hC5e : DiskPointTransport) (P : TwoPatch D)
    {a b : TwoArc P.Boundary} (hab : TwoCompatible a b) :
    InteriorDisjoint (P.classMap hC2b hC5e a) (P.classMap hC2b hC5e b) := by
  obtain ⟨ra, rb, rfl, rfl, x, i, g, s, t, hst, rfl, rfl⟩ := hab
  cases s <;> cases t
  · exact False.elim (hst rfl)
  · exact P.core_spoke_sound hC2b hC4d hC5e x i (winding g)
  · exact (P.core_spoke_sound hC2b hC4d hC5e x i (winding g)).symm
  · exact False.elim (hst rfl)

def TwoPatch.markEmbedding (P : TwoPatch D) : P.Boundary ⊕ Bool ↪ Mark where
  toFun := Sum.elim Subtype.val P.q
  inj' := by
    intro a b he
    cases a with
    | inl x =>
      cases b with
      | inl y => exact congrArg Sum.inl (Subtype.ext he)
      | inr i => exact False.elim (P.boundary_ne x i he)
    | inr i =>
      cases b with
      | inl y => exact False.elim (P.boundary_ne y i he.symm)
      | inr j => exact congrArg Sum.inr (P.q_injective he)

theorem TwoPatch.classMap_ends (hC2b : ArcNonseparation) (hC5e : DiskPointTransport)
    (P : TwoPatch D) (a : TwoArc P.Boundary) :
    (P.classMap hC2b hC5e a).ends = (twoEnds a).map P.markEmbedding := by
  cases a with
  | inner g =>
    simp [classMap, coreVertex, coreSegment, twoEnds, markEmbedding]
    rfl
  | spoke x i g =>
    simp [classMap, twoEnds, markEmbedding]
    rfl

def TwoPatch.weakChart {Face : Type} {K : Complex Vertex}
    (hC2b : ArcNonseparation) (hC4m : MixedEndpointIsotopy)
    (hC4d : DiskInteriorEndpointIsotopy) (hC5e : DiskPointTransport)
    (P : TwoPatch D) (I : Incidence K Mark Face) (d : Face)
    (hends : I.ends = Vertex.ends) (hinside : I.inside d = {P.q false, P.q true})
    (hsound : ∀ v w, InteriorDisjoint v w → I.disjoint v w)
    (hvertex : ∀ v, P.InFace hC2b v → {v} ∈ K.faces)
    (hlocated : ∀ v, P.InFace hC2b v → I.face v = d)
    (hrep : ∀ v, {v} ∈ K.faces → I.face v = d → P.InFace hC2b v) :
    WeakChart I d := by
  let f := P.classMap hC2b hC5e
  have hf (a : TwoArc P.Boundary) : P.InFace hC2b (f a) := by
    cases a with
    | inner g => exact Or.inl ⟨P.coreSegment hC5e, rfl⟩
    | spoke x i g => exact Or.inr ⟨x, i, P.spoke x i (P.frame hC5e x i) (winding g), rfl⟩
  refine ⟨P.Boundary, inferInstance, .two, f, fun a ↦ hvertex _ (hf a),
    fun a ↦ hlocated _ (hf a), ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hends, hinside]
    cases a with
    | inner g => refine ⟨P.q false, ?_, by simp⟩; simp [f, classMap, coreVertex, coreSegment]
    | spoke x i g =>
      refine ⟨P.q i, ?_, ?_⟩
      · simp [f, classMap]
      · cases i <;> simp
  · intro a b hab
    exact hsound _ _ (P.certificate_sound hC2b hC4d hC5e hab)
  · intro a b hab he
    rw [hends] at he
    change (P.classMap hC2b hC5e a).ends = (P.classMap hC2b hC5e b).ends at he
    rw [P.classMap_ends hC2b hC5e a, P.classMap_ends hC2b hC5e b] at he
    exact twoCompatible_ends_ne hab (Finset.map_injective P.markEmbedding he)
  · intro v hv hd
    exact P.covers hC2b hC4m hC4d hC5e (hrep v hv hd)

end Topo.DiskArc.JordanDiskCharts.Patch
