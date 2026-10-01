import Topo.BudgetObjects
import Mathlib.Order.Minimal

/-! The descending-gap argument, using finite incidence components only. -/

namespace Topo.Budget.Map

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
variable (M : Map E F)

theorem active_of_avoids {p q : Finset E} {r : Finset (Atom E F)}
    (hr : M.IsRegion p r) (hno : ∀ e ∈ q, Atom.edge e ∉ r) :
    r ⊆ M.active q := by
  intro a ha
  cases a with
  | face f => exact M.mem_active_face ..
  | edge e => exact (M.mem_active_edge ..).mpr (fun he ↦ hno e he ha)
  | mark v =>
      apply (M.mem_active_mark ..).mpr
      rintro hv
      obtain ⟨e, he, hev⟩ := (M.mem_used q v).mp hv
      have hvn := (M.mem_active_mark ..).mp (hr.2.1 ha)
      exact hno e he ((M.region_edge_endpoint hr hev hvn).mpr ha)

theorem locate_region {p q : Finset E} {r : Finset (Atom E F)}
    (hr : M.IsRegion p r) (hra : r ⊆ M.active q) :
    ∃ s, M.IsRegion q s ∧ r ⊆ s := by
  obtain ⟨a, ha⟩ := hr.1.1
  obtain ⟨s, hs, has⟩ := exists_region M.adj M.adj_symm (M.active q) (hra ha)
  exact ⟨s, hs, connected_subset_region hr.1 hra hs ha has⟩

theorem deleting_edges_merges {p q : Finset E} {r : Finset (Atom E F)}
    (hr : M.IsRegion q r) (hpq : p ⊆ q) :
    ∃ s, M.IsRegion p s ∧ r ⊆ s :=
  M.locate_region hr (hr.2.1.trans (M.active_antitone hpq))

theorem boundary_incident (P : M.ObjectPlanarity) (g : M.Gap) :
    ∃ e ∈ g.owner.1, ∃ b : Bool, Atom.face (M.side (e, b)) ∈ g.atoms := by
  have hn : (M.boundary g.owner.1 g.atoms).Nonempty := by
    rcases P.boundary_shape g.owner g.atoms g.region with
      ⟨e, _, _, he⟩ | ⟨e, f, _, _, _, _, _, he⟩
    · rw [he]; exact Finset.singleton_nonempty _
    · rw [he]; exact ⟨e, by simp⟩
  obtain ⟨e, he⟩ := hn
  obtain ⟨heo, hside⟩ := Finset.mem_filter.mp he
  rcases hside with h | h
  · exact ⟨e, heo, false, h⟩
  · exact ⟨e, heo, true, h⟩

theorem edge_side_adj (e : E) (b : Bool) : M.adj (.edge e) (.face (M.side (e, b))) := by
  cases b
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr rfl)

/-- Corollary 9.7; an edge atom replaces the paper's infinite-boundary argument. -/
theorem different_objects_gaps_ne (P : M.ObjectPlanarity) (g h : M.Gap)
    (hne : g.owner ≠ h.owner) : g.atoms ≠ h.atoms := by
  intro heq
  obtain ⟨e, heo, b, hf⟩ := M.boundary_incident P g
  have hen : e ∉ h.owner.1 := fun hep ↦
    Finset.disjoint_left.mp (M.object_edge_disjoint hne) heo hep
  have her : Atom.edge e ∈ h.atoms := h.region.2.2 _ (heq ▸ hf) _
    ((M.mem_active_edge ..).mpr hen) (M.adj_symm (M.edge_side_adj e b))
  have hen' := (M.mem_active_edge ..).mp (g.region.2.1 (heq.symm ▸ her))
  exact hen' heo

/-- Lemma 9.9. Non-freeness produces a genuinely smaller component, rather
than being defined as the existence of a smaller gap. -/
theorem not_free_smaller (P : M.ObjectPlanarity) (g : M.Gap) (hg : ¬ M.Free g) :
    ∃ h : M.Gap, h.atoms ⊂ g.atoms := by
  classical
  unfold Free at hg
  push Not at hg
  obtain ⟨o, hne, hall⟩ := hg
  obtain ⟨s, hs, holds, _⟩ := M.object_location hne
  obtain ⟨r, t, hr, ht, hrt⟩ := P.separates o
  have choose : ∃ h, M.IsRegion o.1 h ∧ h ≠ s := by
    by_cases hrs : r = s
    · exact ⟨t, ht, by intro hts; exact hrt (hrs.trans hts.symm)⟩
    · exact ⟨r, hr, hrs⟩
  obtain ⟨h, hh, hhs⟩ := choose
  have hd : Disjoint h s := regions_disjoint hh hs hhs
  have hno : ∀ e ∈ g.owner.1, Atom.edge e ∉ h := by
    intro e heo heh
    exact Finset.disjoint_left.mp hd heh (holds e heo)
  have hact := M.active_of_avoids hh hno
  let H : M.Gap := ⟨o, h, hh⟩
  obtain ⟨e, heo, b, hf⟩ := M.boundary_incident P H
  have her := hall e heo
  have hfg : Atom.face (M.side (e, b)) ∈ g.atoms :=
    g.region.2.2 _ her _ (M.mem_active_face ..) (M.edge_side_adj e b)
  have hsub : h ⊆ g.atoms := connected_subset_region hh.1 hact g.region hf hfg
  have heh : Atom.edge e ∉ h := fun h ↦
    ((M.mem_active_edge ..).mp (hh.2.1 h)) heo
  refine ⟨H, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩⟩
  intro heq
  change h = g.atoms at heq
  exact heh (heq.symm ▸ her)

def MinimalGap (g : M.Gap) : Prop :=
  ∀ h : M.Gap, h.atoms ⊆ g.atoms → g.atoms ⊆ h.atoms

theorem minimal_free (P : M.ObjectPlanarity) {g : M.Gap} (hg : M.MinimalGap g) :
    M.Free g := by
  by_contra hn
  obtain ⟨h, hh⟩ := M.not_free_smaller P g hn
  obtain ⟨hsub, hne⟩ := Finset.ssubset_iff_subset_ne.mp hh
  exact hne (Finset.Subset.antisymm hsub (hg h hsub))

/-- Descending chains terminate by the number of atoms, without enumerating maps. -/
theorem minimal_below (g : M.Gap) :
    ∃ h : M.Gap, h.atoms ⊆ g.atoms ∧ M.MinimalGap h := by
  classical
  obtain ⟨h, hh, hmin⟩ := exists_minimalFor_of_wellFoundedLT
    (fun h : M.Gap ↦ h.atoms ⊆ g.atoms) (fun h ↦ h.atoms.card)
    ⟨g, Finset.Subset.refl _⟩
  refine ⟨h, hh, ?_⟩
  intro t ht
  have hc : h.atoms.card ≤ t.atoms.card := hmin (ht.trans hh) (Finset.card_le_card ht)
  exact (Finset.eq_of_subset_of_card_le ht hc).symm ▸ Finset.Subset.refl _

/-- The first assertion of Lemma 9.10. -/
theorem minimal_nested_or_disjoint (P : M.ObjectPlanarity) (g h : M.Gap)
    (hg : M.MinimalGap g) (hne : g.owner ≠ h.owner) :
    g.atoms ⊆ h.atoms ∨ Disjoint g.atoms h.atoms := by
  have hfree := M.minimal_free P hg
  have hno : ∀ e ∈ h.owner.1, Atom.edge e ∉ g.atoms := by
    intro e heo he
    exact hfree h.owner (Ne.symm hne)
      (M.object_all_or_none hne g.region heo he)
  obtain ⟨r, hr, hgr⟩ := M.locate_region g.region (M.active_of_avoids g.region hno)
  by_cases he : r = h.atoms
  · exact Or.inl (he ▸ hgr)
  · exact Or.inr (Finset.disjoint_of_subset_left hgr (regions_disjoint hr h.region he))

/-- The second assertion of Lemma 9.10. -/
theorem minimal_gaps_disjoint (P : M.ObjectPlanarity) (g h : M.Gap)
    (hg : M.MinimalGap g) (hh : M.MinimalGap h) (hne : g.atoms ≠ h.atoms) :
    Disjoint g.atoms h.atoms := by
  by_cases ho : g.owner = h.owner
  · have hrg : M.IsRegion h.owner.1 g.atoms := ho ▸ g.region
    exact regions_disjoint hrg h.region hne
  · rcases M.minimal_nested_or_disjoint P g h hg ho with hsub | hd
    · exact False.elim (hne (Finset.Subset.antisymm hsub (hh g hsub)))
    · exact hd

/-- Lemma 9.11: two disjoint free gaps, independently of legality or mark budget. -/
theorem two_disjoint_free (P : M.ObjectPlanarity) (hb : M.PureBad) [Nonempty E] :
    ∃ g h : M.Gap, M.Free g ∧ M.Free h ∧ Disjoint g.atoms h.atoms := by
  classical
  obtain ⟨o, _⟩ := M.object_cover hb (Classical.choice ‹Nonempty E›)
  obtain ⟨r, s, hr, hs, hne⟩ := P.separates o
  let g : M.Gap := ⟨o, r, hr⟩
  let h : M.Gap := ⟨o, s, hs⟩
  obtain ⟨g', hgr, hmg⟩ := M.minimal_below g
  obtain ⟨h', hhs, hmh⟩ := M.minimal_below h
  exact ⟨g', h', M.minimal_free P hmg, M.minimal_free P hmh,
    Finset.disjoint_of_subset_left hgr
      (Finset.disjoint_of_subset_right hhs (regions_disjoint hr hs hne))⟩

end Topo.Budget.Map
