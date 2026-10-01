import Topo.DiskConeBridge

/-! A chart sufficient for Cone need not be injective on arc classes.
Only coverage of the relevant global vertices and soundness of the local
certificates are used. Endpoint separation is also a certificate consequence.
The type of global vertices can in particular be the genuine SixMarkedSphereArcs quotient. -/

noncomputable section
open Classical

namespace Topo.DiskArc.JordanDiskCharts
universe u v w
variable {V : Type u} {Mark : Type v} {Face : Type w} {K : Complex V}

structure WeakChart (I : Incidence K Mark Face) (d : Face) where
  Boundary : Type u
  boundary_nonempty : Nonempty Boundary
  kind : Kind
  classMap : Arc Boundary kind → V
  vertex : ∀ a, {classMap a} ∈ K.faces
  located : ∀ a, I.face (classMap a) = d
  interior_endpoint : ∀ a, ∃ q, q ∈ I.ends (classMap a) ∧ q ∈ I.inside d
  certificate_sound : ∀ a b, Compatible kind a b → I.disjoint (classMap a) (classMap b)
  certificate_ends : ∀ a b, Compatible kind a b →
    I.ends (classMap a) ≠ I.ends (classMap b)
  covers : ∀ v, {v} ∈ K.faces → I.face v = d → ∃ a, classMap a = v

variable {I : Incidence K Mark Face} {d : Face}

def WeakChart.apexVertex (C : WeakChart I d) : V :=
  letI := C.boundary_nonempty
  C.classMap (apex C.kind)

theorem WeakChart.local_edge (C : WeakChart I d) {a b : Arc C.Boundary C.kind}
    (h : Compatible C.kind a b) : {C.classMap a, C.classMap b} ∈ K.faces :=
  I.edge_of_disjoint _ _ (C.vertex a) (C.vertex b)
    (C.certificate_sound a b h) (C.certificate_ends a b h)

/-- Lemma 10.6 on the specified face. Global inequality pulls back to local
inequality; no converse and hence no class-map injectivity is needed. -/
theorem WeakChart.lemma106 (C : WeakChart I d) :
    {C.apexVertex} ∈ K.faces ∧ I.face C.apexVertex = d ∧
    (∃ q, q ∈ I.ends C.apexVertex ∧ q ∈ I.inside d) ∧
    ∀ v, {v} ∈ K.faces → I.face v = d → v ≠ C.apexVertex →
      {C.apexVertex, v} ∈ K.faces := by
  letI := C.boundary_nonempty
  refine ⟨C.vertex _, C.located _, C.interior_endpoint _, ?_⟩
  intro v hv hd hn
  obtain ⟨a, rfl⟩ := C.covers v hv hd
  exact C.local_edge (apex_compatible C.kind a (fun he ↦ hn (congrArg C.classMap he)))

theorem WeakChart.other_face_edge (C : WeakChart I d) (a : Arc C.Boundary C.kind)
    {v : V} (hv : {v} ∈ K.faces) (hd : I.face v ≠ d) :
    {C.classMap a, v} ∈ K.faces := by
  apply I.edge_of_disjoint _ _ (C.vertex a) hv
  · apply I.different_faces_disjoint _ _ (C.vertex a) hv
    rw [C.located a]
    exact hd.symm
  · intro he
    obtain ⟨q, hqa, hqd⟩ := C.interior_endpoint a
    exact hd (I.endpoint_face v hv d q (he ▸ hqa) hqd)

theorem WeakChart.cone (C : WeakChart I d) (hflag : K.IsFlagDisk) :
    K.IsConeVertex C.apexVertex := by
  letI := C.boundary_nonempty
  apply K.coneVertex_of_flag hflag C.lemma106.1
  intro v hv hn
  by_cases hd : I.face v = d
  · exact C.lemma106.2.2.2 v hv hd hn
  · exact C.other_face_edge (apex C.kind) hv hd

theorem WeakChart.contractible (C : WeakChart I d) (hflag : K.IsFlagDisk) :
    ContractibleSpace K.Realization := K.contractible_of_coneVertex (C.cone hflag)

/-- Existing faithful charts can be forgotten to weak charts. -/
def chartToWeak (C : Chart I d) : WeakChart I d where
  Boundary := C.Boundary
  boundary_nonempty := C.boundary_nonempty
  kind := C.kind
  classMap := C.embed
  vertex := C.vertex
  located := C.located
  interior_endpoint := C.interior_endpoint
  certificate_sound := C.tree_sound
  certificate_ends a b h := by
    rw [C.endpoints a, C.endpoints b]
    exact fun he ↦ compatible_ends_ne C.kind h (Finset.map_injective C.mark he)
  covers := C.complete

end Topo.DiskArc.JordanDiskCharts

namespace Topo.Budget.JordanDiskCharts
universe u
variable {V : Type u} [DecidableEq V] {A : Complex V}

/-- The chart provider no longer needs an injective map into global classes.
It still identifies the actual boundary labels, interior labels and RibbonBudget count. -/
structure WeakFaceChart (loop : V → Prop) (ends : V → Finset Mark)
    {R : Type u} [Fintype R] [DecidableEq R]
    (S : (BadFiltration.ofEndpoints A loop ends).GoodFace)
    (M : Map (LocalEdge S.1) R)
    (I : DiskArc.Incidence ((BadFiltration.ofEndpoints A loop ends).goodLink S) Mark R)
    (d : R) where
  chart : DiskArc.JordanDiskCharts.WeakChart I d
  ends_match : I.ends = ends
  inside_match : I.inside d = Map.inside (M.faceAtoms d)
  boundary_equiv : chart.Boundary ≃ (M.X Finset.univ (M.faceAtoms d))
  mark : chart.Boundary ⊕ Bool → Mark
  endpoints : ∀ a, ends (chart.classMap a) =
    (DiskArc.arcEnds chart.kind a).image mark
  boundary_match : ∀ x, mark (.inl x) = (boundary_equiv x).1
  interior_match : (if chart.kind = .one then {mark (.inr false)}
    else {mark (.inr false), mark (.inr true)}) = I.inside d
  count_match : diskCount chart.kind = Map.k (M.faceAtoms d)

theorem coneHypothesis_of_weak_disk_charts
    (loop : V → Prop) (ends : V → Finset Mark) (hflag : A.IsFlagDisk)
    (R : (s : Finset V) → Type u) [∀ s, Fintype (R s)] [∀ s, DecidableEq (R s)]
    (models : ∀ s, Map (LocalEdge s) (R s))
    (model_loop : ∀ s e, (models s).Loop e ↔ loop e.1)
    (model_ends : ∀ s e, (models s).ends e = ends e.1)
    (planar : ∀ s, s.Nonempty → (BadFiltration.ofEndpoints A loop ends).bv s = s →
      (models s).ObjectPlanarity)
    (legal : ∀ s, s ∈ A.faces → (models s).Legal)
    (incidence : ∀ S : (BadFiltration.ofEndpoints A loop ends).GoodFace,
      DiskArc.Incidence ((BadFiltration.ofEndpoints A loop ends).goodLink S) Mark (R S.1))
    (charts : ∀ (S : (BadFiltration.ofEndpoints A loop ends).GoodFace) (d : R S.1),
      (models S.1).GoodFace ((models S.1).faceAtoms d) →
      Nonempty (WeakFaceChart loop ends S (models S.1) (incidence S) d)) :
    (BadFiltration.ofEndpoints A loop ends).ConeHypothesis := by
  apply coneHypothesis_of_local_budget loop ends R models model_loop model_ends planar legal
  intro S r hr
  obtain ⟨d, rfl⟩ := (models S.1).face_classification hr.1
  obtain ⟨C⟩ := charts S d hr
  exact ⟨C.chart.apexVertex,
    C.chart.cone (BadFiltration.endpoint_goodLink_flag hflag loop ends S)⟩

end Topo.Budget.JordanDiskCharts
