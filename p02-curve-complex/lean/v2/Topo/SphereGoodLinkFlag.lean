import Topo.SphereArcRealization
import Topo.FiltrationIdentities

/-! # The real endpoint graph, Y₀ = X, and Lemma 10.1

`X` is the clique complex of the actual non-loop arc-class graph with distinct
endpoint pairs. Equality with the existing existential zero stage uses RealArcFlagness
simultaneous realization. No abstract disk-model vertex is substituted.
-/

noncomputable section
open Set Topology Classical

namespace Topo.MarkedSphere
open ClassicalInputs
local instance : DecidableEq Vertex := Classical.decEq _

/-- Definition 2.5's graph clique complex on the common ambient class type.
Loop classes have no singleton here; distinct same-endpoint classes have no
edge. All disjointness is the genuine SixMarkedSphereArcs representative-level relation. -/
def X : Topo.Complex Vertex where
  faces := {s | (∀ v ∈ s, ¬ v.Loop) ∧
    ∀ v ∈ s, ∀ w ∈ s, v ≠ w → InteriorDisjoint v w ∧ v.ends ≠ w.ends}
  empty_mem := by simp
  downward hst ht := ⟨fun v hv ↦ ht.1 v (hst hv),
    fun v hv w hw hn ↦ ht.2 v (hst hv) w (hst hw) hn⟩

@[simp] theorem mem_X (s : Finset Vertex) :
    s ∈ X.faces ↔ (∀ v ∈ s, ¬ v.Loop) ∧
      ∀ v ∈ s, ∀ w ∈ s, v ≠ w → InteriorDisjoint v w ∧ v.ends ≠ w.ends := Iff.rfl

theorem X_flag : X.IsFlag := by
  intro s he
  refine ⟨?_, ?_⟩
  · intro v hv
    exact (he v hv v hv).1 v (by simp)
  · intro v hv w hw hn
    exact (he v hv w hw).2 v (by simp) w (by simp) hn

theorem X_flagDisk : X.IsFlagDisk := by
  intro s hv he
  refine ⟨?_, ?_⟩
  · intro v hvs
    exact (hv v hvs).1 v (by simp)
  · intro v hvs w hws hn
    exact (he v hvs w hws hn).2 v (by simp) w (by simp) hn

/-- Lemma 8.5(iii), equality of ACTUAL complexes on actual arc classes. -/
theorem stage_zero_eq_X (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators) :
    badFiltration.stage 0 = X := by
  apply Topo.Complex.ext_faces
  ext s
  rw [stage_zero, mem_X]
  constructor
  · rintro ⟨ha, hl, he⟩
    refine ⟨hl, ?_⟩
    intro v hv w hw hn
    exact ⟨(isFace_iff_pairwise ht hg hc hs s).mp ha v hv w hw hn,
      fun heq ↦ hn (he v hv w hw heq)⟩
  · rintro ⟨hl, he⟩
    refine ⟨simultaneous_realization ht hg hc hs s (fun v hv w hw hn ↦ (he v hv w hw hn).1),
      hl, ?_⟩
    intro v hv w hw heq
    by_contra hn
    exact (he v hv w hw hn).2 heq

/-- The vertices allowed in Lemma 10.1, written with class compatibility.
RealArcFlagness relative realization identifies these with representatives in the
complement of ANY specified realization of S. -/
def LinkVertices (S : badFiltration.GoodFace) : Set Vertex :=
  {v | v ∉ S.1 ∧ ¬ v.Loop ∧
    (∀ w ∈ S.1, InteriorDisjoint v w) ∧
    ∀ w ∈ S.1, ¬ w.Loop → v.ends ≠ w.ends}

/-- An arbitrary good-link face has no bad vertex of its own. -/
theorem goodLink_subset_stage_zero (S : badFiltration.GoodFace) :
    (badFiltration.goodLink S).faces ⊆ (badFiltration.stage 0).faces := by
  intro t ht
  obtain ⟨hd, ha, hb⟩ := (badFiltration.mem_goodLink S t).mp ht
  refine ⟨A.downward Finset.subset_union_right ha, ?_⟩
  have he : badFiltration.bv t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    have hvS : v ∈ S.1 := hb ▸ badFiltration.bv_mono Finset.subset_union_right hv
    exact Finset.disjoint_left.mp hd (badFiltration.bv_subset t hv) hvS
  simp [he]

/-- Fullness is proved, rather than installed in the definition of L_S. -/
theorem mem_goodLink_iff_X (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (S : badFiltration.GoodFace) (t : Finset Vertex) :
    t ∈ (badFiltration.goodLink S).faces ↔
      t ∈ X.faces ∧ ∀ v ∈ t, v ∈ LinkVertices S := by
  constructor
  · intro hlink
    have hx : t ∈ X.faces := by
      rw [← stage_zero_eq_X ht hg hc hs]
      exact goodLink_subset_stage_zero S hlink
    obtain ⟨hd, ha, hb⟩ := (badFiltration.mem_goodLink S t).mp hlink
    refine ⟨hx, ?_⟩
    intro v hv
    have hnS : v ∉ S.1 := fun hvS ↦ Finset.disjoint_left.mp hd hv hvS
    have hnloop : ¬ v.Loop := hx.1 v hv
    refine ⟨hnS, hnloop, ?_, ?_⟩
    · intro w hw
      exact (isFace_iff_pairwise ht hg hc hs (S.1 ∪ t)).mp ha
        v (Finset.mem_union_right S.1 hv) w (Finset.mem_union_left t hw)
        (fun he ↦ hnS (he.symm ▸ hw))
    · intro w hw hnw he
      have hvb : v ∈ badFiltration.bv (S.1 ∪ t) :=
        (bad_vertices _ v).mpr ⟨Finset.mem_union_right S.1 hv,
          Or.inr ⟨hnloop, w, Finset.mem_union_left t hw,
            (fun heq ↦ hnS (heq ▸ hw)), hnw, he.symm⟩⟩
      exact hnS (hb ▸ hvb)
  · rintro ⟨hx, hv⟩
    apply (badFiltration.mem_goodLink S t).mpr
    have hd : Disjoint t S.1 := Finset.disjoint_left.mpr (fun v hvt ↦ (hv v hvt).1)
    refine ⟨hd, ?_, ?_⟩
    · apply simultaneous_realization ht hg hc hs (S.1 ∪ t)
      intro v hvm w hwm hn
      rcases Finset.mem_union.mp hvm with hvs | hvt
      · rcases Finset.mem_union.mp hwm with hws | hwt
        · exact (isFace_iff_pairwise ht hg hc hs S.1).mp S.2.1 v hvs w hws hn
        · exact ((hv w hwt).2.2.1 v hvs).symm
      · rcases Finset.mem_union.mp hwm with hws | hwt
        · exact (hv v hvt).2.2.1 w hws
        · exact (hx.2 v hvt w hwt hn).1
    · apply Finset.Subset.antisymm
      · intro v hvb
        by_cases hvs : v ∈ S.1
        · exact hvs
        obtain ⟨hvm, hl | ⟨hnl, w, hwm, hwv, hnw, he⟩⟩ := (bad_vertices _ v).mp hvb
        · have hvt : v ∈ t := (Finset.mem_union.mp hvm).resolve_left hvs
          exact False.elim (hx.1 v hvt hl)
        · have hvt : v ∈ t := (Finset.mem_union.mp hvm).resolve_left hvs
          rcases Finset.mem_union.mp hwm with hws | hwt
          · exact False.elim ((hv v hvt).2.2.2 w hws hnw he.symm)
          · exact False.elim ((hx.2 v hvt w hwt hwv.symm).2 he.symm)
      · have hbS : badFiltration.bv S.1 = S.1 := S.2.2
        simpa only [hbS] using badFiltration.bv_mono
          (Finset.subset_union_left : S.1 ⊆ S.1 ∪ t)

/-- Lemma 10.1's full-subcomplex assertion. -/
theorem goodLink_eq_full (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (S : badFiltration.GoodFace) :
    badFiltration.goodLink S = X.full (LinkVertices S) := by
  apply Topo.Complex.ext_faces
  ext t
  exact mem_goodLink_iff_X ht hg hc hs S t

/-- Lemma 10.1's flag assertion, now for the actual good link. -/
theorem goodLink_flag (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (S : badFiltration.GoodFace) : (badFiltration.goodLink S).IsFlag := by
  rw [goodLink_eq_full ht hg hc hs S]
  exact X_flag.full (LinkVertices S)

theorem goodLink_flagDisk (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (S : badFiltration.GoodFace) : (badFiltration.goodLink S).IsFlagDisk :=
  Topo.BadFiltration.endpoint_goodLink_flag (arcComplex_flagDisk ht hg hc hs)
    Vertex.Loop Vertex.ends S

/-- The empty good link is X, including the empty face convention. -/
theorem goodLink_empty_eq_X (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators) :
    badFiltration.goodLink badFiltration.emptyGoodFace = X :=
  badFiltration.goodLink_empty.trans (stage_zero_eq_X ht hg hc hs)

end Topo.MarkedSphere
