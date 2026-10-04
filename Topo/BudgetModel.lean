import Topo.BudgetRegions
import Topo.EndpointBadFaces

/-! A finite ribbon graph with complementary-region grouping and marked-point
locations.  The edge type is the arc system itself, not a list of hosts. -/

namespace Topo.Budget

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

namespace Map

@[simp] theorem mem_active_mark (M : Map E F) (q : Finset E) (v : Mark) :
    Atom.mark v ∈ M.active q ↔ v ∉ M.used q := by simp [active, Active]
@[simp] theorem mem_active_edge (M : Map E F) (q : Finset E) (e : E) :
    Atom.edge e ∈ M.active q ↔ e ∉ q := by simp [active, Active]
@[simp] theorem mem_active_face (M : Map E F) (q : Finset E) (f : F) :
    Atom.face f ∈ M.active q := by simp [active, Active]

@[simp] theorem mem_used (M : Map E F) (q : Finset E) (v : Mark) :
    v ∈ M.used q ↔ ∃ e ∈ q, v ∈ M.ends e := Finset.mem_biUnion

theorem used_mono (M : Map E F) {q q' : Finset E} (hq : q ⊆ q') : M.used q ⊆ M.used q' :=
  Finset.biUnion_subset_biUnion_of_subset_left M.ends hq

theorem active_antitone (M : Map E F) {q q' : Finset E} (hq : q ⊆ q') :
    M.active q' ⊆ M.active q := by
  intro a ha
  cases a with
  | face f => exact mem_active_face ..
  | edge e => simpa only [mem_active_edge] using fun he ↦ (mem_active_edge ..).mp ha (hq he)
  | mark v => simpa only [mem_active_mark] using fun hv ↦
      (mem_active_mark ..).mp ha (M.used_mono hq hv)

theorem ends_card (M : Map E F) {e : E} (he : ¬ M.Loop e) : (M.ends e).card = 2 := by
  exact Finset.card_pair he

theorem ends_nonempty (M : Map E F) (e : E) : (M.ends e).Nonempty := by
  exact ⟨M.tail e, by simp [ends]⟩

@[simp] theorem mem_family (M : Map E F) (e f : E) :
    f ∈ M.family e ↔ M.ends f = M.ends e := by simp [family]

theorem family_eq (M : Map E F) {e f : E} (h : M.ends e = M.ends f) :
    M.family e = M.family f := by ext x; simp [h]

theorem used_family (M : Map E F) (e : E) : M.used (M.family e) = M.ends e := by
  ext v
  simp only [mem_used, mem_family]
  exact ⟨fun ⟨f, hf, hv⟩ ↦ hf ▸ hv, fun hv ↦ ⟨e, rfl, hv⟩⟩

@[simp] theorem used_singleton (M : Map E F) (e : E) : M.used {e} = M.ends e := by
  simp [used]

theorem object_nonempty (M : Map E F) (o : M.Object) : o.1.Nonempty := by
  rcases o.2 with ⟨e, _, he⟩ | ⟨e, _, _, he⟩
  · rw [he]; exact Finset.singleton_nonempty _
  · rw [he]; exact ⟨e, (mem_family ..).mpr rfl⟩

theorem object_representative (M : Map E F) (o : M.Object) :
    ∃ e ∈ o.1, M.used o.1 = M.ends e ∧ ∀ f ∈ o.1, M.ends f = M.ends e := by
  rcases o.2 with ⟨e, _, he⟩ | ⟨e, _, _, he⟩
  · refine ⟨e, by simp [he], by simp [he], ?_⟩
    intro f hf
    have hfe : f = e := by simpa [he] using hf
    simp [hfe]
  · refine ⟨e, by simp [he], by simp [he, used_family], ?_⟩
    intro f hf; exact (mem_family ..).mp (he ▸ hf)

theorem object_ends_card_le (M : Map E F) (o : M.Object) : (M.used o.1).card ≤ 2 := by
  obtain ⟨e, _, he, _⟩ := M.object_representative o
  rw [he]
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem object_cover (M : Map E F) (hb : M.PureBad) (e : E) :
    ∃ o : M.Object, e ∈ o.1 := by
  rcases hb e with hl | ⟨f, hfe, hn, _, hef⟩
  · exact ⟨⟨{e}, Or.inl ⟨e, hl, rfl⟩⟩, by simp⟩
  · have hc : 2 ≤ (M.family e).card := by
      have hs : {e, f} ⊆ M.family e := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · simp
        · simpa using hef
      have := Finset.card_le_card hs
      simpa [Finset.card_pair hfe.symm] using this
    exact ⟨⟨M.family e, Or.inr ⟨e, hn, hc, rfl⟩⟩, by simp⟩

end Map
end Topo.Budget
