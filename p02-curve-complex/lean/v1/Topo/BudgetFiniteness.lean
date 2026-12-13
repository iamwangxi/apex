import Topo.BudgetTheorem

/-! Explicit gap counts and the boundary-mark set of an object gap. -/

namespace Topo.Budget.Map

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
variable (M : Map E F)

noncomputable def gaps (o : M.Object) : Finset (Finset (Atom E F)) := by
  classical
  exact Finset.univ.filter (M.IsRegion o.1)

noncomputable def mu (o : M.Object) : ℕ := (M.gaps o).card

@[simp] theorem mem_gaps (o : M.Object) (r : Finset (Atom E F)) :
    r ∈ M.gaps o ↔ M.IsRegion o.1 r := by
  classical
  simp [gaps]

theorem mu_ge_two (P : M.ObjectPlanarity) (o : M.Object) : 2 ≤ M.mu o := by
  classical
  obtain ⟨r, s, hr, hs, hne⟩ := P.separates o
  have hsub : {r, s} ⊆ M.gaps o := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact (M.mem_gaps ..).mpr hr
    · exact (M.mem_gaps ..).mpr hs
  have hc := Finset.card_le_card hsub
  simpa [mu, Finset.card_pair hne] using hc

theorem gap_X (P : M.ObjectPlanarity) (g : M.Gap) :
    M.X g.owner.1 g.atoms = M.used g.owner.1 := by
  apply Finset.Subset.antisymm (M.X_subset_used _ _)
  obtain ⟨e, heo, b, hb⟩ := M.boundary_incident P g
  obtain ⟨d, _, hd, hall⟩ := M.object_representative g.owner
  have heb : e ∈ M.boundary g.owner.1 g.atoms := by
    apply Finset.mem_filter.mpr
    refine ⟨heo, ?_⟩
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  intro v hv
  exact (M.mem_used ..).mpr ⟨e, heb, by simpa [hall e heo, ← hd] using hv⟩

/-- The exact two-gap count for a loop follows from boundary incidence and
separation. It is not another field of the model. -/
theorem loop_mu_eq_two (P : M.ObjectPlanarity) (o : M.Object) {e : E}
    (ho : o.1 = {e}) : M.mu o = 2 := by
  classical
  obtain ⟨r, hr, hfr⟩ := exists_region M.adj M.adj_symm (M.active o.1)
    (M.mem_active_face o.1 (M.side (e, false)))
  obtain ⟨s, hs, hfs⟩ := exists_region M.adj M.adj_symm (M.active o.1)
    (M.mem_active_face o.1 (M.side (e, true)))
  have cases : ∀ t, M.IsRegion o.1 t → t = r ∨ t = s := by
    intro t ht
    let g : M.Gap := ⟨o, t, ht⟩
    obtain ⟨f, hfo, b, hfb⟩ := M.boundary_incident P g
    change f ∈ o.1 at hfo
    change Atom.face (M.side (f, b)) ∈ t at hfb
    have hfe : f = e := by simpa [ho] using hfo
    subst f
    cases b
    · exact Or.inl (regions_eq_of_inter ht hr hfb hfr)
    · exact Or.inr (regions_eq_of_inter ht hs hfb hfs)
  have hset : M.gaps o = {r, s} := by
    ext t
    simp only [mem_gaps, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨cases t, fun ht ↦ ht.elim (fun h ↦ h ▸ hr) (fun h ↦ h ▸ hs)⟩
  have hc := M.mu_ge_two P o
  rw [mu, hset] at *
  by_cases hne : r = s
  · simp [hne] at hc
  · exact Finset.card_pair hne

end Topo.Budget.Map
