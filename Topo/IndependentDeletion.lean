import Topo.FlagSuccessor

/-! The combinatorial and topological content of §6.2, without surface geometry. -/

noncomputable section
open Topology Convexity
namespace Topo.Complex
universe u
variable {V : Type u}
local instance deletionDecidableEqV : DecidableEq V := Classical.decEq V

/-- Distinct vertices of `S` do not span an edge. Unused ambient vertices are allowed. -/
def IndependentVertices (K : Topo.Complex V) (S : Set V) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → {a, b} ∉ K.faces

def deletion (K : Topo.Complex V) (S : Set V) : Topo.Complex V := K.full Sᶜ

theorem deletion_subset (K : Topo.Complex V) (S : Set V) :
    (K.deletion S).faces ⊆ K.faces := fun _ h ↦ h.1

/-- Corollary 6.5: a face contains at most one deleted vertex. -/
theorem IndependentVertices.unique {K : Topo.Complex V} {S : Set V}
    (h : K.IndependentVertices S) {s : Finset V} (hs : s ∈ K.faces)
    {a b : V} (ha : a ∈ s) (hSa : a ∈ S) (hb : b ∈ s) (hSb : b ∈ S) : a = b := by
  by_contra hab
  exact h a hSa b hSb hab (K.downward (by simp [Finset.insert_subset_iff,
    Finset.singleton_subset_iff, ha, hb]) hs)

theorem link_fresh (K : Topo.Complex V) (a : V) (ha : {a} ∈ K.faces) :
    (K.link a ha).Fresh a := by
  intro h
  exact h.1 (by simp)

def closedStar (K : Topo.Complex V) (a : V) (ha : {a} ∈ K.faces) :=
  (K.link a ha).coneAt a

theorem closedStar_subset (K : Topo.Complex V) (a : V) (ha : {a} ∈ K.faces) :
    (K.closedStar a ha).faces ⊆ K.faces := by
  intro s hs
  change a ∉ s.erase a ∧ insert a (s.erase a) ∈ K.faces at hs
  exact K.downward (by intro x hx; by_cases hxa : x = a <;> simp_all) hs.2

theorem link_subset_deletion {K : Topo.Complex V} {S : Set V}
    (h : K.IndependentVertices S) (a : V) (hSa : a ∈ S) (ha : {a} ∈ K.faces) :
    (K.link a ha).faces ⊆ (K.deletion S).faces := by
  intro s hs
  refine ⟨K.downward (Finset.subset_insert a s) hs.2, ?_⟩
  intro b hb hSb
  have he := h.unique hs.2 (Finset.mem_insert_self _ _) hSa
    (Finset.mem_insert_of_mem hb) hSb
  exact hs.1 (he ▸ hb)

/-- The first star intersection identity of Corollary 6.5. -/
theorem closedStar_inter_deletion {K : Topo.Complex V} {S : Set V}
    (h : K.IndependentVertices S) (a : V) (hSa : a ∈ S) (ha : {a} ∈ K.faces) :
    ((K.closedStar a ha).inter (K.deletion S)).faces = (K.link a ha).faces :=
  coneAt_inter_faces _ _ _ (link_subset_deletion h a hSa ha) (by
    intro hm
    exact hm.2 a (by simp) hSa)

theorem closedStar_inter_closedStar {K : Topo.Complex V} {S : Set V}
    (h : K.IndependentVertices S) (a b : V) (hSa : a ∈ S) (hSb : b ∈ S)
    (ha : {a} ∈ K.faces) (hb : {b} ∈ K.faces) (hab : a ≠ b) :
    ((K.closedStar a ha).inter (K.closedStar b hb)).faces =
      ((K.link a ha).inter (K.link b hb)).faces := by
  ext s
  constructor
  · rintro ⟨hsa, hsb⟩
    have hna : a ∉ s := by
      intro has
      have hbs : insert b (s.erase b) ∈ K.faces := hsb.2
      exact h a hSa b hSb hab (K.downward (by
        simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, has, hab]) hbs)
    have hnb : b ∉ s := by
      intro hbs
      exact h b hSb a hSa hab.symm (K.downward (by
        simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hbs, hab.symm]) hsa.2)
    exact ⟨by simpa [closedStar, mem_coneAt, Finset.erase_eq_of_notMem hna] using hsa,
      by simpa [closedStar, mem_coneAt, Finset.erase_eq_of_notMem hnb] using hsb⟩
  · rintro ⟨hsa, hsb⟩
    exact ⟨(K.link a ha).subset_coneAt a hsa, (K.link b hb).subset_coneAt b hsb⟩

/-- Proposition 6.7, in the exact facewise form required by weak-topology gluing. -/
theorem deletionCover (K : Topo.Complex V) (S : Set V) (h : K.IndependentVertices S) :
    BlockCover K (K.deletion S)
      (fun a : {a : V // a ∈ S ∧ {a} ∈ K.faces} ↦ K.closedStar a.1 a.2.2) where
  target_subset := K.deletion_subset S
  block_subset a := K.closedStar_subset a.1 a.2.2
  cover s hs := by
    by_cases hn : ∀ a ∈ s, a ∉ S
    · exact Or.inl ⟨hs, hn⟩
    · push Not at hn
      obtain ⟨a, has, hSa⟩ := hn
      have ha := K.downward (Finset.singleton_subset_iff.mpr has) hs
      refine Or.inr ⟨⟨a, hSa, ha⟩, ?_⟩
      change a ∉ s.erase a ∧ insert a (s.erase a) ∈ K.faces
      exact ⟨Finset.notMem_erase _ _, by simpa [Finset.insert_erase has] using hs⟩
  overlap a b hab := by
    have hne : a.1 ≠ b.1 := fun he ↦ hab (Subtype.ext he)
    rw [K.closedStar_inter_closedStar h a.1 b.1 a.2.1 b.2.1 a.2.2 b.2.2 hne]
    exact fun _ hs ↦ link_subset_deletion h a.1 a.2.1 a.2.2 hs.1

def deletionLocal (K : Topo.Complex V) (S : Set V) (h : K.IndependentVertices S)
    (hc : ∀ a (_hSa : a ∈ S) (ha : {a} ∈ K.faces),
      ContractibleSpace (K.link a ha).Realization)
    (a : {a : V // a ∈ S ∧ {a} ∈ K.faces}) :
    StrongDeformationRetract (inter_subset_left :
      ((K.closedStar a.1 a.2.2).inter (K.deletion S)).faces ⊆
        (K.closedStar a.1 a.2.2).faces) := by
  let : ContractibleSpace (K.link a.1 a.2.2).Realization := hc a.1 a.2.1 a.2.2
  let D := (K.link a.1 a.2.2).strongDeformationRetract_coneAt a.1
    (K.link_fresh a.1 a.2.2)
  exact {
    homotopy := D.homotopy
    continuous := D.continuous
    at_zero := D.at_zero
    at_one := fun x ↦ ⟨(K.link a.1 a.2.2).subset_coneAt a.1 (D.at_one x),
      link_subset_deletion h a.1 a.2.1 a.2.2 (D.at_one x)⟩
    fixed := fun x t ↦ D.fixed_of_mem _ (by
      rw [← closedStar_inter_deletion h a.1 a.2.1 a.2.2]
      exact x.2) t }

/-- Abstract Theorem 6.8. No local finiteness, cardinality, or flag hypothesis. -/
def strongDeformationRetract_deletion (K : Topo.Complex V) (S : Set V)
    (h : K.IndependentVertices S)
    (hc : ∀ a (_hSa : a ∈ S) (ha : {a} ∈ K.faces),
      ContractibleSpace (K.link a ha).Realization) :
    StrongDeformationRetract (K.deletion_subset S) :=
  (K.deletionCover S h).strongDeformationRetract (K.deletionLocal S h hc)

end Topo.Complex
