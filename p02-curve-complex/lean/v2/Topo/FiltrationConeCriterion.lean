import Topo.StratifiedRetraction

/-! # A useful criterion for examples: a cone vertex in no bad face -/

noncomputable section
open Classical

namespace Topo.BadFiltration
universe u
variable {V : Type u} {A : Complex V} (F : BadFiltration A)

theorem notMem_bv_of_avoids {a : V} (ha : ∀ b ∈ F.bad, a ∉ b) (s : Finset V) :
    a ∉ F.bv s := by
  rintro h
  obtain ⟨_, b, hb, _, hab⟩ := F.mem_bv.mp h
  exact ha b hb hab

/-- Adjoining a vertex which occurs in no bad face creates no bad vertices. -/
theorem bv_insert_of_avoids {a : V} (ha : ∀ b ∈ F.bad, a ∉ b) (s : Finset V) :
    F.bv (insert a s) = F.bv s := by
  apply Finset.Subset.antisymm
  · intro v hv
    obtain ⟨_, b, hb, hbs, hvb⟩ := F.mem_bv.mp hv
    have hbs' : b ⊆ s := by
      intro w hw
      rcases Finset.mem_insert.mp (hbs hw) with rfl | hws
      · exact False.elim (ha b hb hw)
      · exact hws
    exact F.witness_subset_bv hb hbs' hvb
  · exact F.bv_mono (Finset.subset_insert _ _)

/-- A globally conical ambient complex with a good apex satisfies all the
positive-stratum link cone hypotheses. This is a sufficient example criterion,
not an extra hypothesis of the main theorem. -/
theorem coneHypothesis_of_good_apex {a : V} (hA : A.IsConeVertex a)
    (ha : ∀ b ∈ F.bad, a ∉ b) : F.ConeHypothesis := by
  intro p S
  have hna : a ∉ S.1.1 := by
    rw [← S.1.2.2]
    exact F.notMem_bv_of_avoids ha _
  refine ⟨a, ?_⟩
  intro t ht
  rw [F.mem_goodLink] at ht ⊢
  have he : S.1.1 ∪ insert a t = insert a (S.1.1 ∪ t) := by ext v; simp
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.disjoint_insert_left.mpr ⟨hna, ht.1⟩
  · rw [he]
    exact hA _ ht.2.1
  · rw [he, F.bv_insert_of_avoids ha, ht.2.2]

end Topo.BadFiltration
