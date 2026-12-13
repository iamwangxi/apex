import Topo.JordanClassChart

/-! Completeness for arbitrary actual contained segments, including orientation
reversal and the clean-boundary exclusion. No normal-form dictionary is assumed. -/

noncomputable section
open Set Topology Classical

namespace Topo.DiskArc.JordanDiskCharts.Patch
open Topo.DiskArc.Patch
open MarkedSphere ClassicalInputs Geometry

variable {D : Set Space} {p q : Mark}

theorem boundary_of_mem_not_inside {z : Space} (hz : z ∈ D)
    (hn : z ∉ interior D) : z ∈ frontier D := by
  by_contra hb
  exact hn ((mem_interior_iff_notMem_frontier hz).mpr hb)

theorem Segment.source_mem (a : Segment D p q) : mark p ∈ D := by
  rw [← a.source]; exact a.contained 0

theorem Segment.target_mem (a : Segment D p q) : mark q ∈ D := by
  rw [← a.target]; exact a.contained 1

def InteriorRepresentative (hC2b : ArcNonseparation) (D : Set Space)
    (v : Vertex) : Prop :=
  ∃ (p q : Mark) (a : Segment D p q),
    (mark p ∈ interior D ∨ mark q ∈ interior D) ∧ a.vertex hC2b = v

theorem OnePatch.interior_eq (P : OnePatch D) {p : Mark}
    (hp : mark p ∈ interior D) : p = P.q :=
  Finset.mem_singleton.mp ((P.inside_exact p).mpr hp)

theorem OnePatch.inFace_of_segment (hC2b : ArcNonseparation) (P : OnePatch D)
    (a : Segment D p q) (hi : mark p ∈ interior D ∨ mark q ∈ interior D) :
    P.InFace hC2b (a.vertex hC2b) := by
  rcases hi with hp | hq
  · have hp' := P.interior_eq hp
    subst p
    have hb : mark q ∈ frontier D := boundary_of_mem_not_inside a.target_mem
      (fun hq ↦ a.distinct (P.interior_eq hq).symm)
    exact ⟨⟨q, hb⟩, a.reverse, a.reverse_vertex hC2b⟩
  · have hq' := P.interior_eq hq
    subst q
    have hb : mark p ∈ frontier D := boundary_of_mem_not_inside a.source_mem
      (fun hp ↦ a.distinct (P.interior_eq hp))
    exact ⟨⟨p, hb⟩, a, rfl⟩

theorem OnePatch.inFace_iff (hC2b : ArcNonseparation) (P : OnePatch D) (v : Vertex) :
    P.InFace hC2b v ↔ InteriorRepresentative hC2b D v := by
  constructor
  · rintro ⟨x, a, rfl⟩
    exact ⟨x.1, P.q, a, Or.inr P.q_inside, rfl⟩
  · rintro ⟨p, q, a, hi, rfl⟩
    exact P.inFace_of_segment hC2b a hi

theorem TwoPatch.interior_cases (P : TwoPatch D) {p : Mark}
    (hp : mark p ∈ interior D) : p = P.q false ∨ p = P.q true := by
  have hm := (P.inside_exact p).mpr hp
  simpa using hm

theorem TwoPatch.inFace_of_core_segment (hC2b : ArcNonseparation) (P : TwoPatch D)
    (a : Segment D p q) (hp : mark p ∈ interior D) (hq : mark q ∈ interior D) :
    P.InFace hC2b (a.vertex hC2b) := by
  rcases P.interior_cases hp with rfl | rfl <;>
    rcases P.interior_cases hq with rfl | rfl
  · exact False.elim (a.distinct rfl)
  · exact Or.inl ⟨a, rfl⟩
  · exact Or.inl ⟨a.reverse, a.reverse_vertex hC2b⟩
  · exact False.elim (a.distinct rfl)

theorem TwoPatch.inFace_of_boundary_segment (hC2b : ArcNonseparation) (P : TwoPatch D)
    (a : Segment D p q) (hp : mark p ∈ frontier D) (hq : mark q ∈ interior D) :
    P.InFace hC2b (a.vertex hC2b) := by
  rcases P.interior_cases hq with rfl | rfl
  · exact Or.inr ⟨⟨p, hp⟩, false, a, rfl⟩
  · exact Or.inr ⟨⟨p, hp⟩, true, a, rfl⟩

theorem TwoPatch.inFace_of_segment (hC2b : ArcNonseparation) (P : TwoPatch D)
    (a : Segment D p q) (hi : mark p ∈ interior D ∨ mark q ∈ interior D) :
    P.InFace hC2b (a.vertex hC2b) := by
  rcases hi with hp | hq
  · by_cases hq : mark q ∈ interior D
    · exact P.inFace_of_core_segment hC2b a hp hq
    · have h := P.inFace_of_boundary_segment hC2b a.reverse
        (boundary_of_mem_not_inside a.target_mem hq) hp
      simpa using h
  · by_cases hp : mark p ∈ interior D
    · exact P.inFace_of_core_segment hC2b a hp hq
    · exact P.inFace_of_boundary_segment hC2b a
        (boundary_of_mem_not_inside a.source_mem hp) hq

theorem TwoPatch.inFace_iff (hC2b : ArcNonseparation) (P : TwoPatch D) (v : Vertex) :
    P.InFace hC2b v ↔ InteriorRepresentative hC2b D v := by
  constructor
  · rintro (⟨a, rfl⟩ | ⟨x, i, a, rfl⟩)
    · exact ⟨P.q false, P.q true, a, Or.inl (P.q_inside false), rfl⟩
    · exact ⟨x.1, P.q i, a, Or.inr (P.q_inside i), rfl⟩
  · rintro ⟨p, q, a, hi, rfl⟩
    exact P.inFace_of_segment hC2b a hi

def boundaryMarks (D : Set Space) : Finset Mark :=
  Finset.univ.filter (fun q ↦ mark q ∈ frontier D)

/-- Geometric Lemma 10.5 for any actual segment: clean boundary and allowed
endpoints force an interior endpoint. The curve is not identified by endpoints. -/
theorem Segment.interior_of_clean (a : Segment D p q)
    {forbidden : Set (Finset Mark)} (hc : CleanBoundary (boundaryMarks D) forbidden)
    (ha : AllowedPair forbidden p q) :
    mark p ∈ interior D ∨ mark q ∈ interior D := by
  by_cases hp : mark p ∈ interior D
  · exact Or.inl hp
  by_cases hq : mark q ∈ interior D
  · exact Or.inr hq
  exact False.elim (clean_excludes_boundary_pair hc
    (by simpa [boundaryMarks] using boundary_of_mem_not_inside a.source_mem hp)
    (by simpa [boundaryMarks] using boundary_of_mem_not_inside a.target_mem hq) ha)

theorem OnePatch.covers_clean_segment (hC2b : ArcNonseparation)
    (hC4m : MixedEndpointIsotopy) (P : OnePatch D) (c : Coordinates D)
    (hc : c.map discZero = mark P.q) (a : Segment D p q)
    {forbidden : Set (Finset Mark)} (hclean : CleanBoundary (boundaryMarks D) forbidden)
    (hallow : AllowedPair forbidden p q) :
    ∃ b : OneArc P.Boundary, P.classMap hC2b c hc b = a.vertex hC2b :=
  P.covers hC2b hC4m c hc
    (P.inFace_of_segment hC2b a (a.interior_of_clean hclean hallow))

theorem TwoPatch.covers_clean_segment (hC2b : ArcNonseparation)
    (hC4m : MixedEndpointIsotopy) (hC4d : DiskInteriorEndpointIsotopy)
    (hC5e : DiskPointTransport) (P : TwoPatch D) (a : Segment D p q)
    {forbidden : Set (Finset Mark)} (hclean : CleanBoundary (boundaryMarks D) forbidden)
    (hallow : AllowedPair forbidden p q) :
    ∃ b : TwoArc P.Boundary, P.classMap hC2b hC5e b = a.vertex hC2b :=
  P.covers hC2b hC4m hC4d hC5e
    (P.inFace_of_segment hC2b a (a.interior_of_clean hclean hallow))

end Topo.DiskArc.JordanDiskCharts.Patch
