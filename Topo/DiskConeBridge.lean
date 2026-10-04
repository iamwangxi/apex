import Topo.DiskFlag
import Topo.DiskClean
import Topo.BudgetBridge
import Topo.BudgetFaces

/-!
# From local disc charts to RibbonBudget and StratifiedContraction

The remaining geometric data are incidence, placement, normal-form charts and
soundness of embedded-tree certificates. No field below says that an apex is
adjacent to every vertex or that a link is a cone. Those conclusions are proved.
This module does not construct these data for an actual marked sphere.
In particular ordinary path-class uniqueness alone does not instantiate
`Chart`: the core's ambient class requires corrected C4d's exact two-mark
condition; spokes require their separate mixed-endpoint dictionary.
-/

noncomputable section
open Classical

namespace Topo.DiskArc

universe u v w
variable {B : Type u}

def arcEnds : (k : Kind) → Arc B k → Finset (B ⊕ Bool)
  | .one, a => {.inl a.1, .inr false}
  | .two, a => twoEnds a

theorem compatible_ends_ne (k : Kind) {a b : Arc B k} (h : Compatible k a b) :
    arcEnds k a ≠ arcEnds k b := by
  cases k with
  | one =>
      intro he
      have hx : (Sum.inl a.1 : B ⊕ Bool) ∈ arcEnds .one b := he ▸ (by simp [arcEnds])
      apply h
      simpa [arcEnds] using hx
  | two => exact twoCompatible_ends_ne h

theorem arc_interior_label (k : Kind) (a : Arc B k) :
    ∃ i : Bool, Sum.inr i ∈ arcEnds k a ∧ (i = false ∨ k = .two) := by
  cases k with
  | one => exact ⟨false, by simp [arcEnds], Or.inl rfl⟩
  | two =>
      change TwoArc B at a
      cases a with
      | inner g => exact ⟨false, by simp [arcEnds, twoEnds], Or.inr rfl⟩
      | spoke x i g => exact ⟨i, by simp [arcEnds, twoEnds], Or.inr rfl⟩

/-- Global geometric facts used by the cone construction, for every vertex.
`disjoint` can be existence of representatives with disjoint interiors.
`endpoint_face` expresses that an interior marked point can be an endpoint
only of a vertex located in that face. -/
structure Incidence {V : Type u} (K : Complex V) (Mark : Type v) (Face : Type w) where
  ends : V → Finset Mark
  disjoint : V → V → Prop
  face : V → Face
  inside : Face → Finset Mark
  endpoint_face : ∀ (a : V), {a} ∈ K.faces → ∀ (d : Face) (q : Mark),
    q ∈ ends a → q ∈ inside d → face a = d
  different_faces_disjoint : ∀ a b, {a} ∈ K.faces → {b} ∈ K.faces →
    face a ≠ face b → disjoint a b
  edge_of_disjoint : ∀ a b, {a} ∈ K.faces → {b} ∈ K.faces →
    disjoint a b → ends a ≠ ends b → {a, b} ∈ K.faces

variable {V : Type u} {Mark : Type v} {Face : Type w} {K : Complex V}

/-- A faithful local normal-form chart for a clean one- or two-point face.
Boundary labels are distinct occurrences (Jordan/single-occurrence obligation).
The class embedding retains the reduced word; endpoint mapping does not define
class identity. Completeness is required only for vertices located in this face. -/
structure Chart (I : Incidence K Mark Face) (d : Face) where
  Boundary : Type u
  boundary_nonempty : Nonempty Boundary
  kind : Kind
  mark : (Boundary ⊕ Bool) ↪ Mark
  embed : Arc Boundary kind ↪ V
  vertex : ∀ a, {embed a} ∈ K.faces
  located : ∀ a, I.face (embed a) = d
  endpoints : ∀ a, I.ends (embed a) = (arcEnds kind a).map mark
  first_inside : mark (.inr false) ∈ I.inside d
  second_inside : kind = .two → mark (.inr true) ∈ I.inside d
  tree_sound : ∀ a b, Compatible kind a b → I.disjoint (embed a) (embed b)
  complete : ∀ a, {a} ∈ K.faces → I.face a = d → ∃ b, embed b = a

variable {I : Incidence K Mark Face} {d : Face}

def Chart.apexVertex (C : Chart I d) : V :=
  letI := C.boundary_nonempty
  C.embed (apex C.kind)

theorem Chart.local_edge (C : Chart I d) {a b : Arc C.Boundary C.kind}
    (h : Compatible C.kind a b) : {C.embed a, C.embed b} ∈ K.faces := by
  apply I.edge_of_disjoint _ _ (C.vertex a) (C.vertex b) (C.tree_sound a b h)
  rw [C.endpoints a, C.endpoints b]
  exact fun he ↦ compatible_ends_ne C.kind h (Finset.map_injective C.mark he)

theorem Chart.interior_endpoint (C : Chart I d) (a : Arc C.Boundary C.kind) :
    ∃ q, q ∈ I.ends (C.embed a) ∧ q ∈ I.inside d := by
  rw [C.endpoints a]
  obtain ⟨i, hi, hkind⟩ := arc_interior_label C.kind a
  refine ⟨C.mark (.inr i), Finset.mem_map.mpr ⟨.inr i, hi, rfl⟩, ?_⟩
  cases i
  · exact C.first_inside
  · exact C.second_inside (hkind.resolve_left (by decide))

/-- Different faces give interior disjointness; the local interior endpoint
also proves that the endpoint pairs differ. -/
theorem Chart.other_face_edge (C : Chart I d) (a : Arc C.Boundary C.kind)
    {b : V} (hb : {b} ∈ K.faces) (hbd : I.face b ≠ d) :
    {C.embed a, b} ∈ K.faces := by
  apply I.edge_of_disjoint _ _ (C.vertex a) hb
  · apply I.different_faces_disjoint _ _ (C.vertex a) hb
    rw [C.located a]
    exact hbd.symm
  · intro he
    obtain ⟨q, hqa, hqd⟩ := C.interior_endpoint a
    exact hbd (I.endpoint_face b hb d q (he ▸ hqa) hqd)

/-- Lemma 10.8 assembly: the apex is constructed from the local word model.
The geometric chart fields are not an apex or cone hypothesis. -/
theorem Chart.cone (C : Chart I d) (hflag : K.IsFlagDisk) :
    K.IsConeVertex C.apexVertex := by
  letI := C.boundary_nonempty
  apply K.coneVertex_of_flag hflag (C.vertex (apex C.kind))
  intro b hb hne
  by_cases hbd : I.face b = d
  · obtain ⟨a, rfl⟩ := C.complete b hb hbd
    have hna : a ≠ apex C.kind := fun he ↦ hne (congrArg C.embed he)
    exact C.local_edge (apex_compatible C.kind a hna)
  · exact C.other_face_edge (apex C.kind) hb hbd

theorem Chart.contractible (C : Chart I d) (hflag : K.IsFlagDisk) :
    ContractibleSpace K.Realization := K.contractible_of_coneVertex (C.cone hflag)

end Topo.DiskArc

namespace Topo.Budget

universe u
variable {V : Type u} [DecidableEq V] {A : Complex V}
variable (loop : V → Prop) (ends : V → Finset Mark)

def diskCount : DiskArc.Kind → ℕ
  | .one => 1
  | .two => 2

/-- Anchors the analytic/local chart to the actual RibbonBudget face and marked labels.
In particular the kind is constrained by k, and boundary leaves are precisely
the boundary marked-point set of the ribbon model. -/
structure FaceChart {R : Type u} [Fintype R] [DecidableEq R]
    (S : (BadFiltration.ofEndpoints A loop ends).GoodFace)
    (M : Map (LocalEdge S.1) R)
    (I : DiskArc.Incidence ((BadFiltration.ofEndpoints A loop ends).goodLink S) Mark R)
    (d : R) where
  chart : DiskArc.Chart I d
  ends_match : I.ends = ends
  inside_match : I.inside d = Map.inside (M.faceAtoms d)
  boundary_equiv : chart.Boundary ≃ (M.X Finset.univ (M.faceAtoms d))
  boundary_match : ∀ x, chart.mark (.inl x) = (boundary_equiv x).1
  count_match : diskCount chart.kind = Map.k (M.faceAtoms d)

/-- Replacement for RibbonBudget's `goodFace_apex` callback. Its output is local charts
and a common global incidence dictionary, not a pre-assumed cone. This remains
conditional on construction of those dictionaries for the actual arc complex. -/
theorem coneHypothesis_of_disk_charts
    (hflag : A.IsFlagDisk)
    (R : (s : Finset V) → Type u) [∀ s, Fintype (R s)] [∀ s, DecidableEq (R s)]
    (models : ∀ s, Map (LocalEdge s) (R s))
    (model_loop : ∀ s e, (models s).Loop e ↔ loop e.1)
    (model_ends : ∀ s e, (models s).ends e = ends e.1)
    (planar : ∀ (s : Finset V), s.Nonempty →
      (BadFiltration.ofEndpoints A loop ends).bv s = s → (models s).ObjectPlanarity)
    (legal : ∀ (s : Finset V), s ∈ A.faces → (models s).Legal)
    (incidence : ∀ S : (BadFiltration.ofEndpoints A loop ends).GoodFace,
      DiskArc.Incidence ((BadFiltration.ofEndpoints A loop ends).goodLink S) Mark (R S.1))
    (charts : ∀ (S : (BadFiltration.ofEndpoints A loop ends).GoodFace) (d : R S.1),
      (models S.1).GoodFace ((models S.1).faceAtoms d) →
      Nonempty (FaceChart loop ends S (models S.1) (incidence S) d)) :
    (BadFiltration.ofEndpoints A loop ends).ConeHypothesis := by
  apply coneHypothesis_of_local_budget loop ends R models model_loop model_ends planar legal
  intro S r hr
  obtain ⟨d, rfl⟩ := (models S.1).face_classification hr.1
  obtain ⟨C⟩ := charts S d hr
  exact ⟨C.chart.apexVertex,
    C.chart.cone (BadFiltration.endpoint_goodLink_flag hflag loop ends S)⟩

end Topo.Budget
