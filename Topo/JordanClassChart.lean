import Topo.TwoMarkedJordanDisk

/-!
A weak chart on an exhibited Jordan disk, with values in the genuine SixMarkedSphereArcs
ambient-isotopy quotient. Neither injectivity nor a distinguished universal
neighbor is a field. `Located` describes vertices with actual representatives
in the patch. The adapter to a link asks only for admissibility and placement.
-/

noncomputable section
open Set Topology Classical

namespace Topo.DiskArc.JordanDiskCharts.Patch
open Topo.DiskArc.Patch
open MarkedSphere ClassicalInputs Geometry

abbrev JordanBoundary (D : Set Space) := {x : Mark // mark x ∈ frontier D}

/-- A real, local geometric chart. The disk and its markings are exhibited;
existence of a good face is not an input. Labels need not be injective on Bool
in the one-point case, and `classMap` has no injectivity requirement. -/
structure JordanChart {D : Set Space} (P : DiskPatch D) (inside : Finset Mark)
    (Located : Vertex → Prop) where
  boundary_nonempty : Nonempty (JordanBoundary D)
  kind : Kind
  interior_label : Bool → Mark
  inside_exact : ∀ q : Mark, q ∈ inside ↔ mark q ∈ interior D
  interior_labels : (if kind = .one then {interior_label false}
    else {interior_label false, interior_label true}) = inside
  classMap : Arc (JordanBoundary D) kind → Vertex
  endpoints : ∀ a, (classMap a).ends =
    (arcEnds kind a).image (Sum.elim Subtype.val interior_label)
  represents : ∀ a, Located (classMap a)
  certificate_sound : ∀ a b, Compatible kind a b →
    InteriorDisjoint (classMap a) (classMap b)
  certificate_ends : ∀ a b, Compatible kind a b →
    (classMap a).ends ≠ (classMap b).ends
  covers : ∀ v, Located v → ∃ a, classMap a = v

variable {D : Set Space} {P : DiskPatch D} {inside : Finset Mark}
  {Located : Vertex → Prop}

def JordanChart.apexVertex (C : JordanChart P inside Located) : Vertex :=
  letI := C.boundary_nonempty
  C.classMap (apex C.kind)

theorem JordanChart.interior_endpoint (C : JordanChart P inside Located)
    (a : Arc (JordanBoundary D) C.kind) :
    ∃ q, q ∈ (C.classMap a).ends ∧ q ∈ inside := by
  rw [C.endpoints]
  obtain ⟨i, hi, hk⟩ := arc_interior_label C.kind a
  refine ⟨C.interior_label i, Finset.mem_image.mpr ⟨.inr i, hi, rfl⟩, ?_⟩
  have hm : C.interior_label i ∈ (if C.kind = .one then
      ({C.interior_label false} : Finset Mark)
      else {C.interior_label false, C.interior_label true}) := by
    rcases hk with rfl | hk
    · split_ifs <;> simp
    · cases i <;> simp [hk]
  exact Eq.mp (congrArg (fun s : Finset Mark ↦ C.interior_label i ∈ s)
    C.interior_labels) hm

/-- Real Lemma 10.6, before any global face-incidence dictionary exists. -/
theorem JordanChart.lemma106 (C : JordanChart P inside Located) :
    Located C.apexVertex ∧
    (∃ q, q ∈ C.apexVertex.ends ∧ q ∈ inside) ∧
    ∀ v, Located v → v ≠ C.apexVertex → {C.apexVertex, v} ∈ A.faces := by
  letI := C.boundary_nonempty
  refine ⟨C.represents _, C.interior_endpoint _, ?_⟩
  intro v hv hn
  obtain ⟨a, rfl⟩ := C.covers v hv
  apply (edge_iff_interiorDisjoint hn.symm).mpr
  exact C.certificate_sound _ _
    (apex_compatible C.kind a (fun he ↦ hn (congrArg C.classMap he)))

/-- Equal-endpoint core normal forms for a fixed chosen leaf (one mark), or
the interior core (two marks). Distinct boundary leaves are not identified. -/
def CoreForm {B : Type} (k : Kind) (base a : Arc B k) : Prop :=
  match k with
  | .one => a.1 = base.1
  | .two => IsInner a

theorem coreForm_eq_apex {B : Type} [Nonempty B] (k : Kind) (a : Arc B k)
    (ha : CoreForm k (apex k) a) : a = apex k := by
  cases k with
  | one =>
    change a.1 = Classical.arbitrary B at ha
    rw [one_normal a, ha]
    rfl
  | two =>
    change IsInner a at ha
    cases a with
    | inner g => exact inner_eq_core g
    | spoke x i g => exact False.elim ha

theorem JordanChart.core_uniform (C : JordanChart P inside Located)
    (a : Arc (JordanBoundary D) C.kind)
    (ha : letI := C.boundary_nonempty; CoreForm C.kind (apex C.kind) a) :
    C.classMap a = C.apexVertex := by
  letI := C.boundary_nonempty
  exact congrArg C.classMap (coreForm_eq_apex C.kind a ha)

/-- Adapter to a specified link. These hypotheses are the remaining global
representative/placement obligations, not local classification or adjacency. -/
def JordanChart.toWeak {Face : Type} {K : Complex Vertex}
    (C : JordanChart P inside Located) (I : Incidence K Mark Face) (d : Face)
    (hends : I.ends = Vertex.ends) (hinside : I.inside d = inside)
    (hsound : ∀ v w, InteriorDisjoint v w → I.disjoint v w)
    (hvertex : ∀ v, Located v → {v} ∈ K.faces)
    (hlocated : ∀ v, Located v → I.face v = d)
    (hrep : ∀ v, {v} ∈ K.faces → I.face v = d → Located v) :
    JordanDiskCharts.WeakChart I d where
  Boundary := JordanBoundary D
  boundary_nonempty := C.boundary_nonempty
  kind := C.kind
  classMap := C.classMap
  vertex a := hvertex _ (C.represents a)
  located a := hlocated _ (C.represents a)
  interior_endpoint a := by rw [hends, hinside]; exact C.interior_endpoint a
  certificate_sound a b h := hsound _ _ (C.certificate_sound a b h)
  certificate_ends a b h := by rw [hends]; exact C.certificate_ends a b h
  covers v hv hd := C.covers v (hrep v hv hd)

theorem OnePatch.inside_exact (P : OnePatch D) (q : Mark) :
    q ∈ ({P.q} : Finset Mark) ↔ mark q ∈ interior D := by
  constructor
  · intro h; simp only [Finset.mem_singleton] at h; subst q; exact P.q_inside
  · intro h
    have he : mark q = mark P.q := Set.mem_singleton_iff.mp
      (P.inside_marks ▸ (show mark q ∈ interior D ∩ marks from ⟨h, Set.mem_range_self q⟩))
    exact Finset.mem_singleton.mpr (mark_injective he)

theorem OnePatch.certificate_ends (hC2b : ArcNonseparation) (P : OnePatch D)
    (c : Coordinates D) (hc : c.map discZero = mark P.q)
    {a b : OneArc P.Boundary} (hab : OneCompatible a b) :
    (P.classMap hC2b c hc a).ends ≠ (P.classMap hC2b c hc b).ends := by
  intro he
  have he' : ({a.1.1, P.q} : Finset Mark) = {b.1.1, P.q} := by
    simpa [OnePatch.classMap] using he
  have hm : a.1.1 = b.1.1 ∨ a.1.1 = P.q := by
    have hm : a.1.1 ∈ ({b.1.1, P.q} : Finset Mark) := he' ▸ (by simp)
    simpa using hm
  rcases hm with heq | heq
  · exact hab (Subtype.ext heq)
  · exact (P.star c hc a.1).distinct heq

/-- The chart is constructed from the disk alone and the named classical
inputs. No global dictionary, apex, Cone or good-face existence is an argument. -/
def OnePatch.jordanChart (hC2b : ArcNonseparation) (hC4m : MixedEndpointIsotopy)
    (hC5e : DiskPointTransport) (P : OnePatch D) :
    JordanChart P.patch {P.q} (P.InFace hC2b) := by
  let c := (P.coordinates hC5e).toCoordinates
  have hc : c.map discZero = mark P.q := (P.coordinates hC5e).center
  refine ⟨(inferInstanceAs (Nonempty P.Boundary)), .one, fun _ ↦ P.q,
    P.inside_exact, by simp,
    P.classMap hC2b c hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; simp [OnePatch.classMap, arcEnds]
  · intro a; exact ⟨a.1, P.star c hc a.1, rfl⟩
  · intro a b hab; exact P.star_sound hC2b c hc hab
  · intro a b hab; exact P.certificate_ends hC2b c hc hab
  · intro v hv; exact P.covers hC2b hC4m c hc hv

theorem TwoPatch.inside_exact (P : TwoPatch D) (q : Mark) :
    q ∈ ({P.q false, P.q true} : Finset Mark) ↔ mark q ∈ interior D := by
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> exact P.q_inside _
  · intro h
    have hm : mark q ∈ ({mark (P.q false), mark (P.q true)} : Set Space) :=
      P.inside_marks ▸ (show mark q ∈ interior D ∩ marks from ⟨h, Set.mem_range_self q⟩)
    rcases hm with he | he <;> simp [mark_injective he]

def TwoPatch.jordanChart (hC2b : ArcNonseparation) (hC4m : MixedEndpointIsotopy)
    (hC4d : DiskInteriorEndpointIsotopy) (hC5e : DiskPointTransport) (P : TwoPatch D) :
    JordanChart P.patch {P.q false, P.q true} (P.InFace hC2b) := by
  refine ⟨(inferInstanceAs (Nonempty P.Boundary)), .two, P.q, P.inside_exact, by simp,
    P.classMap hC2b hC5e, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [P.classMap_ends hC2b hC5e a, Finset.map_eq_image]
    rfl
  · intro a
    cases a with
    | inner g => exact Or.inl ⟨P.coreSegment hC5e, rfl⟩
    | spoke x i g =>
      exact Or.inr ⟨x, i, P.spoke x i (P.frame hC5e x i) (winding g), rfl⟩
  · intro a b hab; exact P.certificate_sound hC2b hC4d hC5e hab
  · intro a b hab he
    rw [P.classMap_ends hC2b hC5e a, P.classMap_ends hC2b hC5e b] at he
    exact twoCompatible_ends_ne hab (Finset.map_injective P.markEmbedding he)
  · intro v hv; exact P.covers hC2b hC4m hC4d hC5e hv

/-- All core representatives in any boundary/endpoint frame have this SAME
global class. This geometric statement, unlike model `core_uniform`, uses C4d. -/
theorem TwoPatch.geometric_core_uniform (hC2b : ArcNonseparation)
    (hC4d : DiskInteriorEndpointIsotopy) (hC5e : DiskPointTransport) (P : TwoPatch D)
    (a : Segment D (P.q false) (P.q true)) :
    a.vertex hC2b = P.coreVertex hC2b hC5e :=
  core_class_unique hC2b hC4d P.patch (P.q_inside false) (P.q_inside true)
    (P.exact true) a (P.coreSegment hC5e)

/-- One-point uniformity is for a FIXED boundary leaf. Different leaves have
different endpoint pairs and hence cannot represent a single global class. -/
theorem OnePatch.geometric_core_uniform (hC2b : ArcNonseparation)
    (hC4m : MixedEndpointIsotopy) (P : OnePatch D) (x : P.Boundary)
    (a b : Segment D x.1 P.q) : a.vertex hC2b = b.vertex hC2b :=
  one_class_unique hC2b hC4m P (patchCoordinates P.patch) x a b

end Topo.DiskArc.JordanDiskCharts.Patch
