import Topo.FiniteSurgeryChainCertificates
import Topo.StratifiedRetraction

/-! Identify the naive positive-intersection bad filtration and expose the
stronger cone condition required by the existing stratified retraction. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.FiniteSurgeryChain
open ClassicalInputs
local instance (priority := 10000) finiteSurgeryChainFiltrationDecidableEq : DecidableEq Vertex :=
  Classical.decEq Vertex

def intersectionFiltration (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) : BadFiltration A where
  bad := {s | ∃ v : Vertex, 0 < crossingRank ht hg β v ∧ s = {v}}

theorem mem_intersection_bv (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) (s : Finset Vertex) (v : Vertex) :
    v ∈ (intersectionFiltration ht hg β).bv s ↔
      v ∈ s ∧ 0 < crossingRank ht hg β v := by
  rw [BadFiltration.mem_bv]
  constructor
  · rintro ⟨hv, b, ⟨w, hw, rfl⟩, _hb, hvw⟩
    have he : v = w := Finset.mem_singleton.mp hvw
    exact ⟨hv, he ▸ hw⟩
  · rintro ⟨hv, hr⟩
    exact ⟨hv, {v}, ⟨v, hr, rfl⟩, Finset.singleton_subset_iff.mpr hv, by simp⟩

theorem mem_intersection_stage_zero (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) (s : Finset Vertex) :
    s ∈ ((intersectionFiltration ht hg β).stage 0).faces ↔
      s ∈ A.faces ∧ ∀ v ∈ s, crossingRank ht hg β v = 0 := by
  rw [BadFiltration.mem_stage]
  constructor
  · rintro ⟨hf, hb⟩
    have he : (intersectionFiltration ht hg β).bv s = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hb)
    refine ⟨hf, ?_⟩
    intro v hv
    by_contra hn
    have hm := (mem_intersection_bv ht hg β s v).mpr ⟨hv, Nat.pos_of_ne_zero hn⟩
    simp only [he, Finset.notMem_empty] at hm
  · rintro ⟨hf, hz⟩
    have he : (intersectionFiltration ht hg β).bv s = ∅ := by
      ext v
      simp only [mem_intersection_bv, Finset.notMem_empty, iff_false, not_and]
      intro hv
      simp [hz v hv]
    exact ⟨hf, by simp [he]⟩

/-- The naive zero stage really is the same star whose weak realization was
proved contractible. No positive-layer cone hypothesis follows from this. -/
theorem intersection_stage_zero_eq_star (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators) (β : EssentialArc) :
    (intersectionFiltration ht hg β).stage 0 =
      A.closedStar (classOf β) (singleton_face _) := by
  apply Complex.ext_faces
  ext s
  rw [mem_intersection_stage_zero, mem_star_iff_rank_zero ht hg hc hs]

/-- A cone in a good link must have rank ZERO and work for EVERY good-link
face simultaneously. A strictly lower positive rank does not satisfy this. -/
theorem goodLink_cone_requirements (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (β : EssentialArc) (S : (intersectionFiltration ht hg β).GoodFace)
    (a : Vertex) (ha : ((intersectionFiltration ht hg β).goodLink S).IsConeVertex a) :
    crossingRank ht hg β a = 0 ∧ a ∉ S.1 ∧
      ∀ t ∈ ((intersectionFiltration ht hg β).goodLink S).faces,
        S.1 ∪ insert a t ∈ A.faces := by
  let F := intersectionFiltration ht hg β
  have hsingle := (F.mem_goodLink S {a}).mp ha.singleton_mem
  have hnot : a ∉ S.1 := by
    simpa using (Finset.disjoint_singleton_left.mp hsingle.1)
  have hz : crossingRank ht hg β a = 0 := by
    by_contra hn
    have hm := (mem_intersection_bv ht hg β (S.1 ∪ {a}) a).mpr
      ⟨by simp, Nat.pos_of_ne_zero hn⟩
    rw [hsingle.2.2] at hm
    exact hnot hm
  exact ⟨hz, hnot, fun t ht ↦ ((F.mem_goodLink S (insert a t)).mp (ha t ht)).2.1⟩

end Topo.MarkedSphere.FiniteSurgeryChain
