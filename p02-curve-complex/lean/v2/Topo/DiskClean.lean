import Topo.DiskArcCertificates
import Topo.BudgetFiniteness
import Topo.BudgetTheorem

/-! # Clean boundary exclusion, without identifying classes by endpoints -/

noncomputable section

namespace Topo.DiskArc

universe u v
variable {P : Type u} [DecidableEq P]

/-- The endpoint test for a non-loop good-link vertex. It says nothing about
the identity of its arc class. -/
def AllowedPair (forbidden : Set (Finset P)) (a b : P) : Prop :=
  a ≠ b ∧ {a, b} ∉ forbidden

def CleanBoundary (boundary : Finset P) (forbidden : Set (Finset P)) : Prop :=
  ∀ a ∈ boundary, ∀ b ∈ boundary, a ≠ b → {a, b} ∈ forbidden

/-- Lemma 10.5, including the loop exclusion when the endpoints coincide. -/
theorem clean_excludes_boundary_pair {boundary : Finset P} {forbidden : Set (Finset P)}
    (hc : CleanBoundary boundary forbidden) {a b : P}
    (ha : a ∈ boundary) (hb : b ∈ boundary) : ¬ AllowedPair forbidden a b := by
  rintro ⟨hne, hf⟩
  exact hf (hc a ha b hb hne)

/-- With each endpoint either on the boundary or in the interior, an allowed
non-loop class has an interior endpoint. This does not require finite classes. -/
theorem clean_has_interior_endpoint {boundary interior : Finset P}
    {forbidden : Set (Finset P)} (hc : CleanBoundary boundary forbidden)
    {a b : P} (ha : a ∈ boundary ∪ interior) (hb : b ∈ boundary ∪ interior)
    (hab : AllowedPair forbidden a b) : a ∈ interior ∨ b ∈ interior := by
  rcases Finset.mem_union.mp ha with ha | ha
  · rcases Finset.mem_union.mp hb with hb | hb
    · exact False.elim (clean_excludes_boundary_pair hc ha hb hab)
    · exact Or.inr hb
  · exact Or.inl ha

end Topo.DiskArc

namespace Topo.Budget.Map

variable {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
variable (M : Map E F)

/-- RibbonBudget's exact repeated-pair data supply the combinatorial Lemma 10.5. -/
theorem clean_excludes_boundary_arc {r : Finset (Atom E F)}
    (hc : M.Clean Finset.univ r) {a b : Mark}
    (ha : a ∈ M.X Finset.univ r) (hb : b ∈ M.X Finset.univ r) :
    ¬ Topo.DiskArc.AllowedPair (↑M.repeatedPairs : Set (Finset Mark)) a b := by
  apply Topo.DiskArc.clean_excludes_boundary_pair _ ha hb
  exact hc

theorem goodFace_excludes_boundary_arc {r : Finset (Atom E F)} (hr : M.GoodFace r)
    {a b : Mark} (ha : a ∈ M.X Finset.univ r) (hb : b ∈ M.X Finset.univ r) :
    ¬ Topo.DiskArc.AllowedPair (↑M.repeatedPairs : Set (Finset Mark)) a b := by
  obtain ⟨_, g, _, _, hc, _⟩ := hr
  exact M.clean_excludes_boundary_arc hc ha hb

/-- A good-face local model does have a boundary leaf. This uses RibbonBudget's object
planarity; Jordan closure and single occurrence are still geometric obligations. -/
theorem goodFace_boundary_nonempty (P : M.ObjectPlanarity) (hp : M.PureBad)
    {r : Finset (Atom E F)} (hr : M.GoodFace r) : (M.X Finset.univ r).Nonempty := by
  obtain ⟨_, g, rfl, hg, _, _⟩ := hr
  rw [M.free_X hp hg, M.gap_X P g]
  obtain ⟨e, he⟩ := M.object_nonempty g.owner
  exact ⟨M.tail e, (M.mem_used ..).mpr ⟨e, he, by simp [ends]⟩⟩

end Topo.Budget.Map
