import Topo.JordanPatchCoverage

/-! Budget assembly with geometric Jordan witnesses, rather than a class-chart
provider. Good-face existence is proved by RibbonBudget inside the assembly theorem. -/

noncomputable section
open Set Topology Classical

namespace Topo.DiskArc.JordanDiskCharts.Patch
open Topo.DiskArc.Patch
open MarkedSphere ClassicalInputs Geometry

variable {D : Set Space}

def JordanChart.changeLocated {P : DiskPatch D} {inside : Finset Mark}
    {L L' : Vertex → Prop} (C : JordanChart P inside L) (h : ∀ v, L v ↔ L' v) :
    JordanChart P inside L' where
  boundary_nonempty := C.boundary_nonempty
  kind := C.kind
  interior_label := C.interior_label
  inside_exact := C.inside_exact
  interior_labels := C.interior_labels
  classMap := C.classMap
  endpoints := C.endpoints
  represents a := (h _).mp (C.represents a)
  certificate_sound := C.certificate_sound
  certificate_ends := C.certificate_ends
  covers v hv := C.covers v ((h v).mpr hv)

inductive GoodPatch (D : Set Space)
  | one : OnePatch D → GoodPatch D
  | two : TwoPatch D → GoodPatch D

def GoodPatch.patch : GoodPatch D → DiskPatch D
  | .one P => P.patch
  | .two P => P.patch

def GoodPatch.inside : GoodPatch D → Finset Mark
  | .one P => {P.q}
  | .two P => {P.q false, P.q true}

def GoodPatch.kind : GoodPatch D → Kind
  | .one _ => .one
  | .two _ => .two

/-- Fully constructed local chart; its domain is ALL actual interior-endpoint
segment classes in the given Jordan disk. -/
def GoodPatch.chart (hC2b : ArcNonseparation) (hC4m : MixedEndpointIsotopy)
    (hC4d : DiskInteriorEndpointIsotopy) (hC5e : DiskPointTransport)
    (P : GoodPatch D) :
    JordanChart P.patch P.inside (InteriorRepresentative hC2b D) :=
  match P with
  | .one P => (P.jordanChart hC2b hC4m hC5e).changeLocated (P.inFace_iff hC2b)
  | .two P => (P.jordanChart hC2b hC4m hC4d hC5e).changeLocated (P.inFace_iff hC2b)

@[simp] theorem GoodPatch.chart_kind (hC2b : ArcNonseparation)
    (hC4m : MixedEndpointIsotopy) (hC4d : DiskInteriorEndpointIsotopy)
    (hC5e : DiskPointTransport) (P : GoodPatch D) :
    (P.chart hC2b hC4m hC4d hC5e).kind = P.kind := by
  cases P <;> rfl

/-- Real Lemma 10.6 directly from the Jordan witness. The vertex is produced
by the proof, and the conclusion concerns actual sphere arc classes. -/
theorem GoodPatch.lemma106 (hC2b : ArcNonseparation) (hC4m : MixedEndpointIsotopy)
    (hC4d : DiskInteriorEndpointIsotopy) (hC5e : DiskPointTransport) (P : GoodPatch D) :
    ∃ v₀ : Vertex, InteriorRepresentative hC2b D v₀ ∧
      (∃ q, q ∈ v₀.ends ∧ q ∈ P.inside) ∧
      ∀ v, InteriorRepresentative hC2b D v → v ≠ v₀ → {v₀, v} ∈ A.faces :=
  ⟨(P.chart hC2b hC4m hC4d hC5e).apexVertex,
    (P.chart hC2b hC4m hC4d hC5e).lemma106⟩

end Topo.DiskArc.JordanDiskCharts.Patch

namespace Topo.Budget.JordanDiskCharts
open MarkedSphere ClassicalInputs DiskArc DiskArc.JordanDiskCharts.Patch

variable {R : Type} [Fintype R] [DecidableEq R]

/-- Exactly what the Jordan/ObjectPlanarity and fixed-system realization work
must supply. There is no class map, local classification, disjoint certificate,
uniform core, good-face existence, apex or Cone field. `sound` identifies the
generic incidence predicate with actual existential interior disjointness. -/
structure FaceWitness (hC2b : ArcNonseparation)
    (S : badFiltration.GoodFace) (M : Map (LocalEdge S.1) R)
    (I : Incidence (badFiltration.goodLink S) Mark R) (d : R) where
  carrier : Set Space
  disk : GoodPatch carrier
  ends_real : I.ends = Vertex.ends
  inside_real : I.inside d = disk.inside
  inside_budget : I.inside d = Map.inside (M.faceAtoms d)
  boundary_budget : ∀ q : Mark,
    q ∈ M.X Finset.univ (M.faceAtoms d) ↔ mark q ∈ frontier carrier
  count_budget : diskCount disk.kind = Map.k (M.faceAtoms d)
  sound : ∀ v w, InteriorDisjoint v w → I.disjoint v w
  admissible : ∀ v, InteriorRepresentative hC2b carrier v →
    {v} ∈ (badFiltration.goodLink S).faces
  located : ∀ v, InteriorRepresentative hC2b carrier v → I.face v = d
  representatives : ∀ v, {v} ∈ (badFiltration.goodLink S).faces → I.face v = d →
    InteriorRepresentative hC2b carrier v

variable {hC2b : ArcNonseparation} {S : badFiltration.GoodFace}
  {M : Map (LocalEdge S.1) R} {I : Incidence (badFiltration.goodLink S) Mark R} {d : R}

def FaceWitness.boundaryEquiv (W : FaceWitness hC2b S M I d) :
    JordanBoundary W.carrier ≃ (M.X Finset.univ (M.faceAtoms d)) where
  toFun x := ⟨x.1, (W.boundary_budget x.1).mpr x.2⟩
  invFun x := ⟨x.1, (W.boundary_budget x.1).mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Construct the weak chart and all anchors from the geometric face witness. -/
def FaceWitness.weakFaceChart (hC4m : MixedEndpointIsotopy)
    (hC4d : DiskInteriorEndpointIsotopy) (hC5e : DiskPointTransport)
    (W : FaceWitness hC2b S M I d) :
    WeakFaceChart Vertex.Loop Vertex.ends S M I d := by
  let C := W.disk.chart hC2b hC4m hC4d hC5e
  refine ⟨C.toWeak I d W.ends_real W.inside_real W.sound W.admissible
    W.located W.representatives, W.ends_real, W.inside_budget,
    W.boundaryEquiv, Sum.elim Subtype.val C.interior_label, C.endpoints,
    fun _ ↦ rfl, ?_, ?_⟩
  · exact C.interior_labels.trans W.inside_real.symm
  · exact (congrArg diskCount (GoodPatch.chart_kind hC2b hC4m hC4d hC5e W.disk)).trans
      W.count_budget

/-- The genuine sphere's ConeHypothesis, conditional only on the remaining
global Budget/placement dictionaries and the explicitly named classical inputs.
The local chart, its coverage and its unified core are constructed here. -/
theorem coneHypothesis_of_jordan_patches
    (hC2b : ArcNonseparation) (hC4m : MixedEndpointIsotopy)
    (hC4d : DiskInteriorEndpointIsotopy) (hC5e : DiskPointTransport)
    (hflag : A.IsFlagDisk)
    (R : (s : Finset Vertex) → Type) [∀ s, Fintype (R s)] [∀ s, DecidableEq (R s)]
    (models : ∀ s, Map (LocalEdge s) (R s))
    (model_loop : ∀ s e, (models s).Loop e ↔ Vertex.Loop e.1)
    (model_ends : ∀ s e, (models s).ends e = Vertex.ends e.1)
    (planar : ∀ s, s.Nonempty → badFiltration.bv s = s → (models s).ObjectPlanarity)
    (legal : ∀ s, s ∈ A.faces → (models s).Legal)
    (incidence : ∀ S : badFiltration.GoodFace,
      Incidence (badFiltration.goodLink S) Mark (R S.1))
    (patches : ∀ (S : badFiltration.GoodFace) (d : R S.1),
      (models S.1).GoodFace ((models S.1).faceAtoms d) →
      Nonempty (FaceWitness hC2b S (models S.1) (incidence S) d)) :
    badFiltration.ConeHypothesis := by
  apply coneHypothesis_of_weak_disk_charts Vertex.Loop Vertex.ends hflag R models
    model_loop model_ends planar legal incidence
  intro S d hd
  obtain ⟨W⟩ := patches S d hd
  exact ⟨W.weakFaceChart hC4m hC4d hC5e⟩

end Topo.Budget.JordanDiskCharts
