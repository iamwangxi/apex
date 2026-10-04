import Topo.BudgetTheorem
import Topo.StratifiedRetraction

/-! Transport from an actual StratifiedContraction stratum to the finite model. The second theorem
is an assembly interface: its good-face-to-apex input is the still-unformalized
Cone lemma, explicitly a parameter rather than a claimed result. -/

namespace Topo.Budget

universe u
variable {V : Type u} [DecidableEq V] {A : Topo.Complex V}
variable (loop : V → Prop) (ends : V → Finset Mark)

abbrev LocalEdge (s : Finset V) := {v : V // v ∈ s}

theorem local_used {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset V) (M : Map (LocalEdge s) R)
    (hends : ∀ e, M.ends e = ends e.1) : M.used Finset.univ = s.biUnion ends := by
  ext v
  rw [M.mem_used, Finset.mem_biUnion]
  constructor
  · rintro ⟨e, _, he⟩
    exact ⟨e.1, e.2, hends e ▸ he⟩
  · rintro ⟨w, hw, hv⟩
    let e : LocalEdge s := ⟨w, hw⟩
    exact ⟨e, Finset.mem_univ _, (hends e).symm ▸ hv⟩

theorem pureBad_of_stratum {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset V) (M : Map (LocalEdge s) R)
    (hloop : ∀ e, M.Loop e ↔ loop e.1) (hends : ∀ e, M.ends e = ends e.1)
    (hb : (Topo.BadFiltration.ofEndpoints A loop ends).bv s = s) : M.PureBad := by
  intro e
  have he : e.1 ∈ (Topo.BadFiltration.ofEndpoints A loop ends).bv s := by
    rw [hb]; exact e.2
  rw [Topo.BadFiltration.mem_bv_ofEndpoints] at he
  rcases he.2 with he | ⟨hn, f, hf, hfe, hnf, hef⟩
  · exact Or.inl ((hloop e).mpr he)
  · let f' : LocalEdge s := ⟨f, hf⟩
    refine Or.inr ⟨f', ?_, fun h ↦ hn ((hloop e).mp h),
      fun h ↦ hnf ((hloop f').mp h), ?_⟩
    · intro h
      exact hfe (congrArg Subtype.val h)
    · rw [hends f', hends e]
      exact hef

theorem budget_for_stratum {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset V) (hne : s.Nonempty) (M : Map (LocalEdge s) R)
    (hloop : ∀ e, M.Loop e ↔ loop e.1) (hends : ∀ e, M.ends e = ends e.1)
    (hb : (Topo.BadFiltration.ofEndpoints A loop ends).bv s = s)
    (P : M.ObjectPlanarity) (hl : M.Legal) : ∃ r, M.GoodFace r := by
  obtain ⟨v, hv⟩ := hne
  letI : Nonempty (LocalEdge s) := ⟨⟨v, hv⟩⟩
  exact M.budget P hl (pureBad_of_stratum loop ends s M hloop hends hb)

theorem used_le_four_for_stratum {R : Type*} [Fintype R] [DecidableEq R]
    (s : Finset V) (hne : s.Nonempty) (M : Map (LocalEdge s) R)
    (hloop : ∀ e, M.Loop e ↔ loop e.1) (hends : ∀ e, M.ends e = ends e.1)
    (hb : (Topo.BadFiltration.ofEndpoints A loop ends).bv s = s)
    (P : M.ObjectPlanarity) (hl : M.Legal) : (s.biUnion ends).card ≤ 4 := by
  obtain ⟨v, hv⟩ := hne
  letI : Nonempty (LocalEdge s) := ⟨⟨v, hv⟩⟩
  rw [← local_used ends s M hends]
  exact (M.used_le_four P hl (pureBad_of_stratum loop ends s M hloop hends hb)).1

/-- If a genuine Cone construction is later supplied on each good face, StratifiedContraction's
actual vertex hypothesis follows. The local maps must be supplied uniformly
for every positive stratum; a census of embedding types does not do this. -/
theorem coneHypothesis_of_local_budget
    (R : (s : Finset V) → Type*) [∀ s, Fintype (R s)] [∀ s, DecidableEq (R s)]
    (models : ∀ s, Map (LocalEdge s) (R s))
    (model_loop : ∀ s e, (models s).Loop e ↔ loop e.1)
    (model_ends : ∀ s e, (models s).ends e = ends e.1)
    (planar : ∀ (s : Finset V), s.Nonempty →
      (Topo.BadFiltration.ofEndpoints A loop ends).bv s = s →
      (models s).ObjectPlanarity)
    (legal : ∀ (s : Finset V), s ∈ A.faces → (models s).Legal)
    (goodFace_apex : ∀ (S : (Topo.BadFiltration.ofEndpoints A loop ends).GoodFace)
      (r : Finset (Atom (LocalEdge S.1) (R S.1))), (models S.1).GoodFace r →
      ∃ a, ((Topo.BadFiltration.ofEndpoints A loop ends).goodLink S).IsConeVertex a) :
    (Topo.BadFiltration.ofEndpoints A loop ends).ConeHypothesis := by
  intro p S
  have hne := (Topo.BadFiltration.ofEndpoints A loop ends).layer_nonempty S
  obtain ⟨r, hr⟩ := budget_for_stratum loop ends S.1.1 hne (models S.1.1)
    (model_loop S.1.1) (model_ends S.1.1) S.1.2.2
    (planar S.1.1 hne S.1.2.2) (legal S.1.1 S.1.2.1)
  exact goodFace_apex S.1 r hr

end Topo.Budget
