import Topo.RibbonConnectivity

/-! General boundary-walk counting for loop-free embedded graphs. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.ClassicalInputs.PlanarComplement
open MarkedSphere RealRibbon
variable {E : Type} [Fintype E] {G : ArcSystem E} {N : RegularNeighborhood G}
  {F : Type} [Fintype F] [Nonempty F] (P : PlanarComplement N F)

theorem facePerm_ne_self (hl : ∀ e, ¬ (G.arc e).Loop) (d : E × Bool) :
    P.ribbon.facePerm d ≠ d := by
  intro he
  have ho := P.ribbon_rotation_origin (Budget.Map.flip d)
  change P.ribbon.origin (P.ribbon.facePerm d) =
    P.ribbon.origin (Budget.Map.flip d) at ho
  rw [he] at ho
  have hends : P.ribbon.tail d.1 ≠ P.ribbon.head d.1 := by
    intro h
    apply hl d.1
    change (G.arc d.1).ends.card = 1
    rw [← P.ribbon_ends, Budget.Map.ends, h]
    simp
  rcases d with ⟨e, b⟩
  cases b <;> simp [Budget.Map.origin, Budget.Map.flip] at ho <;> exact hends (by tauto)

theorem walk_card_two (hG : G.vertices = usedMarks G Finset.univ)
    (hl : ∀ e, ¬ (G.arc e).Loop) (b : Σ f, Fin (P.boundaryCount f)) :
    2 ≤ (P.walk b).card := by
  obtain ⟨d, hd⟩ := P.walk_nonempty hG b
  have hp : P.ribbon.facePerm d ∈ P.walk b := by
    rw [P.walk_eq_orbit hd]
    exact pow_mem_orbit (Budget.Map.flip.trans P.rotation) d 1
  have hsub : {d, P.ribbon.facePerm d} ⊆ P.walk b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hd
    · exact hp
  have hc := Finset.card_le_card hsub
  simpa [Finset.card_pair (P.facePerm_ne_self hl d).symm] using hc

theorem sum_walk_card : ∑ b : Σ f, Fin (P.boundaryCount f), (P.walk b).card =
    Fintype.card (E × Bool) := by
  have hc : Finset.univ.biUnion P.walk = Finset.univ := by
    ext d
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact P.dart_boundary_exists d
  rw [← Finset.card_univ, ← hc]
  exact (Finset.card_biUnion (fun b _ c _ h ↦ P.walks_disjoint b c h)).symm

theorem boundary_sum_le_edges (hG : G.vertices = usedMarks G Finset.univ)
    (hl : ∀ e, ¬ (G.arc e).Loop) :
    (∑ f, P.boundaryCount f) ≤ Fintype.card E := by
  have h := Finset.sum_le_sum (fun b (_ : b ∈ Finset.univ) ↦ P.walk_card_two hG hl b)
  rw [P.sum_walk_card] at h
  simpa using h

end Topo.ClassicalInputs.PlanarComplement
