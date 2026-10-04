import Topo.FiniteSurgeryChainFiniteSurgery
import Topo.FiniteSurgeryChainPosition

/-! The zero-intersection target and finite surgery interface for the actual
six-mark sphere arc complex. A geometric descending step is not postulated. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.FiniteSurgeryChain
open ClassicalInputs
open Complex.FiniteSurgeryChain
local instance (priority := 10000) finiteSurgeryChainSphereDecidableEq : DecidableEq Vertex :=
  Classical.decEq Vertex

theorem star_contractible (α : Vertex) :
    ContractibleSpace (A.closedStar α (singleton_face α)).Realization :=
  closedStar_contractible α (singleton_face α)

theorem FiniteCrossings.of_disjoint {a b : Arc} (h : Disjoint a.interior b.interior) :
    FiniteCrossings a b := by
  have he := Set.disjoint_iff_inter_eq_empty.mp h
  refine ⟨by rw [he]; exact Set.finite_empty, ?_⟩
  intro x hx
  exact False.elim (Set.disjoint_left.mp h hx.1 hx.2)

/-- Candidates retain finite transverse crossings and a genuine essential
representative of the vertex class; `ncard` of an infinite set is never used. -/
def crossingCandidate (β : EssentialArc) (v : Vertex) (n : ℕ) : Prop :=
  ∃ a : EssentialArc, classOf a = v ∧ FiniteCrossings a.1 β.1 ∧
    crossingCount a.1 β.1 = n

theorem crossingCandidate_exists (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) (v : Vertex) : ∃ n, crossingCandidate β v n := by
  obtain ⟨b, hi, hf⟩ := graph_general_position ht hg (singleSystem β.1) v.rep.1
  let a : EssentialArc := ⟨b, (isotopic_essential hi).mp v.rep.2⟩
  exact ⟨crossingCount b β.1, a,
    ((classOf_eq_iff v.rep a).mpr hi).symm.trans v.rep_class, hf (), rfl⟩

/-- Self-class is assigned zero without assuming an unproved parallel-copy
theorem. Other classes use the attained minimum against the fixed base. -/
def crossingRank (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) (v : Vertex) : ℕ :=
  if v = classOf β then 0 else Nat.find (crossingCandidate_exists ht hg β v)

@[simp] theorem crossingRank_self (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) : crossingRank ht hg β (classOf β) = 0 := by
  simp [crossingRank]

theorem crossingRank_spec (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) (v : Vertex) (hne : v ≠ classOf β) :
    crossingCandidate β v (crossingRank ht hg β v) := by
  simpa [crossingRank, hne] using Nat.find_spec (crossingCandidate_exists ht hg β v)

theorem crossingRank_le (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) (v : Vertex) {n : ℕ} (hn : crossingCandidate β v n) :
    crossingRank ht hg β v ≤ n := by
  by_cases hne : v = classOf β
  · simp [crossingRank, hne]
  · simpa [crossingRank, hne] using Nat.find_min' (crossingCandidate_exists ht hg β v) hn

theorem crossingCount_map (a b : Arc) (h : FixedHomeomorph) :
    crossingCount (a.map h) (b.map h) = crossingCount a b := by
  rw [crossingCount, ← a.map_interior h, ← b.map_interior h,
    ← Set.image_inter h.1.injective]
  exact Set.ncard_image_of_injective _ h.1.injective

/-- All candidate counts can be transported through an exhibited ambient
isotopy of the base; the moving arc stays in its original quotient class. -/
theorem crossingCandidate_transport {β γ : EssentialArc} {v : Vertex} {n : ℕ}
    (hi : AmbientIsotopic marks β.1.1 γ.1.1) (hn : crossingCandidate β v n) :
    crossingCandidate γ v n := by
  obtain ⟨H, hH⟩ := hi
  obtain ⟨a, ha, hf, hc⟩ := hn
  let h := isotopySlice H 1
  have hb : β.map h = γ := Subtype.ext (Subtype.ext hH)
  refine ⟨a.map h, (classOf_isotopy_map a H).symm.trans ha, ?_, ?_⟩
  · rw [← hb]
    exact hf.map h
  · change crossingCount (a.1.map h) γ.1 = n
    rw [← hb]
    exact (crossingCount_map a.1 β.1 h).trans hc

/-- The rank depends on the base's ambient-isotopy class, not on the chosen
subset representative. This does not assert surgery-class invariance. -/
theorem crossingRank_eq_of_classOf_eq (ht : RelativeTameness) (hg : GraphGeneralPosition)
    {β γ : EssentialArc} (hclass : classOf β = classOf γ) (v : Vertex) :
    crossingRank ht hg β v = crossingRank ht hg γ v := by
  have hi := (classOf_eq_iff β γ).mp hclass
  by_cases hv : v = classOf β
  · rw [hv, crossingRank_self, hclass, crossingRank_self]
  · have hv' : v ≠ classOf γ := fun he ↦ hv (he.trans hclass.symm)
    apply Nat.le_antisymm
    · exact crossingRank_le ht hg β v
        (crossingCandidate_transport hi.symm (crossingRank_spec ht hg γ v hv'))
    · exact crossingRank_le ht hg γ v
        (crossingCandidate_transport hi (crossingRank_spec ht hg β v hv))

/-- An attained rank representative has no empty bigon against the fixed base.
Individual representatives from this theorem are not yet jointly disjoint
whenever their classes span an edge. -/
theorem crossingRank_rep_no_bigons (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hs : BigonSurgeryWithSpectators) (β : EssentialArc) (v : Vertex)
    (hne : v ≠ classOf β) :
    ∃ a : EssentialArc, classOf a = v ∧ FiniteCrossings a.1 β.1 ∧
      crossingCount a.1 β.1 = crossingRank ht hg β v ∧
      ¬ Nonempty (EmptyBigon a.1 β.1) := by
  obtain ⟨a, ha, hf, hn⟩ := crossingRank_spec ht hg β v hne
  refine ⟨a, ha, hf, hn, ?_⟩
  rintro ⟨W⟩
  let G := singleSystem β.1
  obtain ⟨b, hi, hbf, hlt⟩ := G.descent_at_emptyBigon hs a.1 (fun _ ↦ hf) () W
  let b' : EssentialArc := ⟨b, (isotopic_essential hi).mp a.2⟩
  have hclass : classOf b' = v := ((classOf_eq_iff a b').mpr hi).symm.trans ha
  have hle := crossingRank_le ht hg β v ⟨b', hclass, hbf (), rfl⟩
  have hlt' : crossingCount b β.1 < crossingCount a.1 β.1 := by
    simpa [G, singleSystem, ArcSystem.totalCrossings] using hlt
  rw [hn] at hlt'
  exact (Nat.not_lt_of_ge hle) hlt'

/-- Rank zero is exactly adjacency to the base in the actual complex,
including the diagonal. The reverse direction uses only existing disk moves. -/
theorem crossingRank_zero_iff (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (β : EssentialArc) (v : Vertex) :
    crossingRank ht hg β v = 0 ↔ {classOf β, v} ∈ A.faces := by
  by_cases he : v = classOf β
  · subst v
    constructor
    · intro _
      simpa using singleton_face (classOf β)
    · intro _
      exact crossingRank_self ht hg β
  constructor
  · intro hz
    obtain ⟨a, ha, hf, hn⟩ := crossingRank_spec ht hg β v he
    have hd : Disjoint a.1.interior β.1.interior :=
      (crossingCount_eq_zero_iff hf).mp (hn.trans hz)
    convert (edge_iff_interiorDisjoint (Ne.symm he)).mpr
      ⟨β, a, rfl, ha, hd.symm⟩ using 1
    ext x
    simp
  · intro hedge
    have hd : InteriorDisjoint v (classOf β) := by
      apply InteriorDisjoint.symm
      apply (edge_iff_interiorDisjoint (Ne.symm he)).mp
      convert hedge using 1
      ext x
      simp
    let G := singleSystem β.1
    obtain ⟨a, ha, had⟩ := G.disjoin_essential ht hg hc hs v.rep (fun _ ↦
      disjointable_of_classes v.rep β v.rep_class rfl hd)
    have hdis : Disjoint a.1.interior β.1.interior := had ()
    have hfinite := FiniteCrossings.of_disjoint hdis
    apply Nat.eq_zero_of_le_zero
    exact crossingRank_le ht hg β v
      ⟨a, ha.trans v.rep_class, hfinite, (crossingCount_eq_zero_iff hfinite).mpr hdis⟩

/-- For a face, all zero-rank vertices can be joined to the same base vertex.
This proves that the zero layer is the actual closed star, not just a model. -/
theorem face_in_star_iff_rank_zero (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (β : EssentialArc) (s : Finset Vertex) (hface : s ∈ A.faces) :
    insert (classOf β) s ∈ A.faces ↔ ∀ v ∈ s, crossingRank ht hg β v = 0 := by
  constructor
  · intro h v hv
    apply (crossingRank_zero_iff ht hg hc hs β v).mpr
    exact A.downward (by simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hv]) h
  · intro hz
    apply arcComplex_flag ht hg hc hs
    intro v hv w hw
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · simpa using singleton_face (classOf β)
      · exact (crossingRank_zero_iff ht hg hc hs β w).mp (hz w hw)
    · rcases Finset.mem_insert.mp hw with rfl | hw
      · simpa [Finset.pair_comm] using
          (crossingRank_zero_iff ht hg hc hs β v).mp (hz v hv)
      · exact A.downward (by simp [Finset.insert_subset_iff,
          Finset.singleton_subset_iff, hv, hw]) hface

theorem mem_star_iff_rank_zero (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (β : EssentialArc) (s : Finset Vertex) :
    s ∈ (A.closedStar (classOf β) (singleton_face _)).faces ↔
      s ∈ A.faces ∧ ∀ v ∈ s, crossingRank ht hg β v = 0 := by
  rw [mem_closedStar_iff]
  constructor
  · intro h
    have hf := A.downward (Finset.subset_insert _ _) h
    exact ⟨hf, (face_in_star_iff_rank_zero ht hg hc hs β s hf).mp h⟩
  · rintro ⟨hf, hz⟩
    exact (face_in_star_iff_rank_zero ht hg hc hs β s hf).mpr hz

/-- An exhibited finite surgery chain certifies the inclusion of this exact
subcomplex of A as nullhomotopic. This does not assert such chains exist. -/
theorem inclusion_nullhomotopic_of_chain (F : Complex Vertex) (hFA : F.faces ⊆ A.faces)
    (α : Vertex) (g : VertexMap F A)
    (hchain : Relation.ReflTransGen VertexMap.Contiguous (VertexMap.ofInclusion hFA) g)
    (hstar : g.InStar α) :
    (⟨Complex.inclusion hFA, Complex.continuous_inclusion hFA⟩ :
      C(F.Realization, A.Realization)).Nullhomotopic := by
  simpa using VertexMap.nullhomotopic_of_chain_to_star hchain hstar

end Topo.MarkedSphere.FiniteSurgeryChain
