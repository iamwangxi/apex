import Topo.JordanPatchArcs

noncomputable section
open Set Topology Classical

namespace Topo.DiskArc.JordanDiskCharts.Patch
open Topo.DiskArc.Patch
open MarkedSphere ClassicalInputs Geometry JordanDiskCharts

/-- One actual Jordan patch, with its exact interior and boundary markings.
This is a witness for a specified face, not existence of a good face. -/
structure OnePatch (D : Set Space) where
  patch : DiskPatch D
  q : Mark
  inside_marks : interior D ∩ marks = {mark q}
  boundary_nonempty : ∃ x : Mark, mark x ∈ frontier D

variable {D : Set Space}

abbrev OnePatch.Boundary (P : OnePatch D) := {x : Mark // mark x ∈ frontier D}

instance (P : OnePatch D) : Nonempty P.Boundary := by
  obtain ⟨x, hx⟩ := P.boundary_nonempty
  exact ⟨⟨x, hx⟩⟩

theorem OnePatch.q_inside (P : OnePatch D) : mark P.q ∈ interior D := by
  have h : mark P.q ∈ interior D ∩ marks := P.inside_marks.symm ▸ Set.mem_singleton _
  exact h.1

def OnePatch.coordinates (P : OnePatch D) (hC5e : DiskPointTransport) :
    OneFrame D (Classical.arbitrary P.Boundary).1 P.q :=
  Classical.choice (oneFrame_exists hC5e P.patch _ _
    (Classical.arbitrary P.Boundary).2 P.q_inside)

def radialDiskCurve (u : ClosedDisk) : C(unitInterval, ClosedDisk) where
  toFun t := ⟨((1 - (t : ℝ)) : ℝ) • u.1, by
    apply (show ‖((1 - (t : ℝ)) : ℝ) • u.1‖ ≤ 1 →
      ((1 - (t : ℝ)) : ℝ) • u.1 ∈ ClosedDisk from fun h ↦ by
        simpa only [ClosedDisk, Metric.mem_closedBall, dist_zero_right] using h)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [t.2.2])]
    have hu : ‖u.1‖ ≤ 1 := by simpa only [ClosedDisk, Metric.mem_closedBall, dist_zero_right] using u.2
    nlinarith [norm_nonneg u.1, t.2.1, t.2.2]⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop

theorem radialDiskCurve_norm (u : ClosedDisk) (hu : ‖u.1‖ = 1) (t : unitInterval) :
    ‖(radialDiskCurve u t).1‖ = 1 - (t : ℝ) := by
  have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  change ‖((1 - (t : ℝ)) : ℝ) • u.1‖ = 1 - (t : ℝ)
  rw [norm_smul, Real.norm_eq_abs, hu, mul_one, abs_of_nonneg ht]

theorem radialDiskCurve_injective (u : ClosedDisk) (hu : ‖u.1‖ = 1) :
    Function.Injective (radialDiskCurve u) := by
  intro s t he
  have hn := congrArg (fun z : ClosedDisk ↦ ‖z.1‖) he
  rw [radialDiskCurve_norm u hu, radialDiskCurve_norm u hu] at hn
  apply Subtype.ext
  linarith

def OnePatch.star (P : OnePatch D) (c : Coordinates D)
    (hc : c.map discZero = mark P.q) (x : P.Boundary) : Segment D x.1 P.q := by
  let u := c.equiv.symm ⟨mark x.1,
    by simpa only [P.patch.closed.closure_eq] using frontier_subset_closure x.2⟩
  have hu : ‖u.1‖ = 1 := (c.boundary u).mp (by simpa [u] using x.2)
  let f := c.map.comp (radialDiskCurve u)
  have hf0 : f 0 = mark x.1 := by
    change c.map (radialDiskCurve u 0) = mark x.1
    have he : radialDiskCurve u 0 = u := by apply Subtype.ext; simp [radialDiskCurve]
    rw [he]
    exact congrArg Subtype.val (c.equiv.apply_symm_apply _)
  have hf1 : f 1 = mark P.q := by
    change c.map (radialDiskCurve u 1) = mark P.q
    have he : radialDiskCurve u 1 = discZero := by apply Subtype.ext; simp [radialDiskCurve, discZero]
    rw [he, hc]
  have hfi : Function.Injective f := c.injective.comp (radialDiskCurve_injective u hu)
  have hi : ∀ t : unitInterval, t ≠ 0 → f t ∈ interior D := by
    intro t ht
    apply (c.inside _).mpr
    rw [radialDiskCurve_norm u hu]
    have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun he ↦ ht (Subtype.ext he.symm))
    linarith
  refine ⟨f, hfi, ?_, hf0, hf1, fun t ↦ (c.equiv _).2, fun t ht _ ↦ hi t ht, ?_⟩
  · intro he
    have hx : mark x.1 ∈ interior D := he ▸ P.q_inside
    exact Set.disjoint_left.mp disjoint_interior_frontier hx x.2
  · intro t ht0 ht1 hm
    have hq : f t = mark P.q := Set.mem_singleton_iff.mp
      (P.inside_marks ▸ (show f t ∈ interior D ∩ marks from ⟨hi t ht0, hm⟩))
    exact ht1 (hfi (hq.trans hf1.symm))

theorem one_class_unique (hC2b : ArcNonseparation) (hC4m : MixedEndpointIsotopy)
    (P : OnePatch D) (c : Coordinates D) (x : P.Boundary)
    (a b : Segment D x.1 P.q) : a.vertex hC2b = b.vertex hC2b := by
  let H := linearDiskHomotopy (a.pull c) (b.pull c)
  have hi (s t : unitInterval) (hs : s ≠ 0) : c.map (H (s, t)) ∈ interior D := by
    have ain : a.curve s ∈ interior D := by
      by_cases hs1 : s = 1
      · simpa [hs1, a.target] using P.q_inside
      · exact a.inside s hs hs1
    have bin : b.curve s ∈ interior D := by
      by_cases hs1 : s = 1
      · simpa [hs1, b.target] using P.q_inside
      · exact b.inside s hs hs1
    apply (c.inside _).mpr
    exact linearDiskHomotopy_inside _ _ s t
      ((c.inside _).mp (by simpa using ain)) ((c.inside _).mp (by simpa using bin))
  apply Segment.mixed_class_eq hC2b hC4m P.patch x.2 P.q_inside
  refine ⟨c.map.comp H, ?_, ?_, ?_, ?_, fun s t ↦ (c.equiv _).2, ?_⟩
  · intro s; simp [H, Segment.witness]
  · intro s; simp [H, Segment.witness]
  · intro t
    have he : a.pull c 0 = b.pull c 0 := c.injective (by simp [a.source, b.source])
    simp [H, linearDiskHomotopy_fixed _ _ he, Segment.witness]
  · intro t
    have he : a.pull c 1 = b.pull c 1 := c.injective (by simp [a.target, b.target])
    simp [H, linearDiskHomotopy_fixed _ _ he, Segment.witness]
  · intro s t hz
    by_cases hs : s = 0
    · subst s
      have he : a.pull c 0 = b.pull c 0 := c.injective (by simp [a.source, b.source])
      have he' : c.map (H (0, t)) = mark x.1 := by
        simp [H, linearDiskHomotopy_fixed _ _ he, a.source]
      exact hz.2 (by simp [he', Segment.witness])
    · have he : c.map (H (s, t)) = mark P.q := Set.mem_singleton_iff.mp
        (P.inside_marks ▸
          (show c.map (H (s, t)) ∈ interior D ∩ marks from ⟨hi s t hs, hz.1⟩))
      exact hz.2 (by simp [he, Segment.witness])

theorem radialDiskCurve_disjoint {u v : ClosedDisk} (hu : ‖u.1‖ = 1)
    (hv : ‖v.1‖ = 1) (hne : u ≠ v) {s t : unitInterval} (hs : s ≠ 1) :
    radialDiskCurve u s ≠ radialDiskCurve v t := by
  intro he
  have hn := congrArg (fun z : ClosedDisk ↦ ‖z.1‖) he
  rw [radialDiskCurve_norm u hu, radialDiskCurve_norm v hv] at hn
  have hst : s = t := Subtype.ext (by linarith)
  subst t
  have he' := congrArg Subtype.val he
  change (1 - (s : ℝ)) • u.1 = (1 - (s : ℝ)) • v.1 at he'
  have hcoef : (1 - (s : ℝ)) ≠ 0 := by
    intro h
    apply hs
    exact Subtype.ext (sub_eq_zero.mp h).symm
  exact hne (Subtype.ext ((smul_right_injective _ hcoef) he'))

theorem OnePatch.star_sound (hC2b : ArcNonseparation) (P : OnePatch D)
    (c : Coordinates D) (hc : c.map discZero = mark P.q) {x y : P.Boundary}
    (hne : x ≠ y) : InteriorDisjoint ((P.star c hc x).vertex hC2b)
      ((P.star c hc y).vertex hC2b) := by
  refine ⟨(P.star c hc x).essentialArc hC2b, (P.star c hc y).essentialArc hC2b,
    rfl, rfl, Set.disjoint_left.mpr ?_⟩
  rintro z ⟨⟨s, hs⟩, hm⟩ ⟨⟨t, ht⟩, _⟩
  have he := hs.trans ht.symm
  have hs1 : s ≠ 1 := by
    intro he1
    have hsq := (P.star c hc x).target
    exact hm (by rw [← hs, he1, hsq]; exact Set.mem_range_self P.q)
  let u := c.equiv.symm ⟨mark x.1,
    by simpa only [P.patch.closed.closure_eq] using frontier_subset_closure x.2⟩
  let v := c.equiv.symm ⟨mark y.1,
    by simpa only [P.patch.closed.closure_eq] using frontier_subset_closure y.2⟩
  have huv : u ≠ v := by
    intro huv
    have he' := congrArg c.map huv
    have hxy : x.1 = y.1 := mark_injective (by simpa [u, v, Coordinates.map] using he')
    exact hne (Subtype.ext hxy)
  apply radialDiskCurve_disjoint ((c.boundary u).mp (by simpa [u] using x.2))
    ((c.boundary v).mp (by simpa [v] using y.2)) huv hs1
  apply c.injective
  exact he

def OnePatch.classMap (hC2b : ArcNonseparation) (P : OnePatch D)
    (c : Coordinates D) (hc : c.map discZero = mark P.q) (a : OneArc P.Boundary) : Vertex :=
  (P.star c hc a.1).vertex hC2b

def OnePatch.InFace (hC2b : ArcNonseparation) (P : OnePatch D) (v : Vertex) : Prop :=
  ∃ x : P.Boundary, ∃ a : Segment D x.1 P.q, a.vertex hC2b = v

/-- Coverage is proved from actual contained representatives, rather than
being postulated as a normal-form dictionary or a class-map injection. -/
theorem OnePatch.covers (hC2b : ArcNonseparation) (hC4m : MixedEndpointIsotopy)
    (P : OnePatch D) (c : Coordinates D) (hc : c.map discZero = mark P.q)
    {v : Vertex} (hv : P.InFace hC2b v) :
    ∃ a : OneArc P.Boundary, P.classMap hC2b c hc a = v := by
  obtain ⟨x, a, rfl⟩ := hv
  exact ⟨oneArc x, one_class_unique hC2b hC4m P c x (P.star c hc x) a⟩

/-- The remaining arguments concern the embedding of the specified face in
the global link: vertex admissibility, face location and representative coverage.
None asserts adjacency, a unified apex, a cone, or good-face existence. -/
def OnePatch.weakChart {Face : Type} {K : Complex Vertex}
    (hC2b : ArcNonseparation) (hC4m : MixedEndpointIsotopy) (hC5e : DiskPointTransport)
    (P : OnePatch D) (I : Incidence K Mark Face) (d : Face)
    (hends : I.ends = Vertex.ends) (hinside : I.inside d = {P.q})
    (hsound : ∀ v w, InteriorDisjoint v w → I.disjoint v w)
    (hvertex : ∀ v, P.InFace hC2b v → {v} ∈ K.faces)
    (hlocated : ∀ v, P.InFace hC2b v → I.face v = d)
    (hrep : ∀ v, {v} ∈ K.faces → I.face v = d → P.InFace hC2b v) :
    WeakChart I d := by
  let c := (P.coordinates hC5e).toCoordinates
  have hc : c.map discZero = mark P.q := (P.coordinates hC5e).center
  let f := P.classMap hC2b c hc
  have hf (a : OneArc P.Boundary) : P.InFace hC2b (f a) :=
    ⟨a.1, P.star c hc a.1, rfl⟩
  refine ⟨P.Boundary, inferInstance, .one, f, fun a ↦ hvertex _ (hf a),
    fun a ↦ hlocated _ (hf a), ?_, ?_, ?_, ?_⟩
  · intro a
    refine ⟨P.q, ?_, ?_⟩
    · rw [hends]; simp [f, classMap]
    · simp [hinside]
  · intro a b hab
    exact hsound _ _ (P.star_sound hC2b c hc hab)
  · intro a b hab he
    rw [hends] at he
    have he' : ({a.1.1, P.q} : Finset Mark) = {b.1.1, P.q} := by
      simpa [f, classMap] using he
    have hm : a.1.1 = b.1.1 ∨ a.1.1 = P.q := by
      have hm : a.1.1 ∈ ({b.1.1, P.q} : Finset Mark) := he' ▸ (by simp)
      simpa using hm
    rcases hm with heq | heq
    · exact hab (Subtype.ext heq)
    · exact (P.star c hc a.1).distinct heq
  · intro v hv hd
    exact P.covers hC2b hC4m c hc (hrep v hv hd)

end Topo.DiskArc.JordanDiskCharts.Patch
