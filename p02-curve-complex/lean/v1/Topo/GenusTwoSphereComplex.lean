import Topo.GenusTwoCoverInputs

/-! The literal marked-sphere X of Definition 2.5, independent of whether
the simultaneous-representative arc complex A has yet been proved flag. -/
noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.GenusTwoSphere
abbrev Vertex := {v : MarkedSphere.Vertex // ¬ v.Loop}
local instance (priority := 10000) vertexDecidableEq : DecidableEq Vertex := Classical.decEq _

def Adjacent (a b : Vertex) : Prop :=
  MarkedSphere.InteriorDisjoint a.1 b.1 ∧ a.1.ends ≠ b.1.ends

theorem adjacent_symm {a b : Vertex} (h : Adjacent a b) : Adjacent b a :=
  ⟨h.1.symm, h.2.symm⟩

def X : Topo.Complex Vertex where
  faces := {s | ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Adjacent a b}
  empty_mem := by simp
  downward hst ht := fun a ha b hb hab ↦ ht a (hst ha) b (hst hb) hab

theorem X_flag : X.IsFlag := by
  intro s hs a ha b hb hab
  exact hs a ha b hb a (by simp) b (by simp) hab

theorem X_singleton (a : Vertex) : {a} ∈ X.faces := by
  intro b hb c hc hbc
  simp only [Finset.mem_singleton] at hb hc
  exact (hbc (hb.trans hc.symm)).elim

/-- The unresolved Proposition 6.1 target. This definition states a GOAL;
it is not used as a classical hypothesis anywhere in GenusTwoCurveGeometry. -/
def Proposition61 : Prop :=
  Nonempty (Topo.Complex.SimplicialEquiv GenusTwo.KPrime X)

end Topo.GenusTwoSphere
