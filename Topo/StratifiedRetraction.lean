import Topo.LayerRetraction
import Topo.ComposeDeformation

/-! # The abstract stratified strong deformation retraction theorem -/

noncomputable section
open ContinuousMap

namespace Topo.BadFiltration
universe u
variable {V : Type u} {A : Complex V} (F : BadFiltration A)

/-- First retract the highest layer, then recursively retract the remaining
layers. At `N = 12` the order is exactly `12, 11, …, 1`. -/
def finiteRetraction (hcone : F.ConeHypothesis) : (N : ℕ) →
    Complex.StrongDeformationRetract (F.stage_mono (Nat.zero_le N))
  | 0 => Complex.StrongDeformationRetract.refl (F.stage 0)
  | N + 1 => (F.layerRetraction hcone N).trans (finiteRetraction hcone N)

/-- Main construction. Its only mathematical hypotheses are the cone vertices
of the positive good links and a finite bound on the number of bad vertices. -/
def strongDeformationRetraction (N : ℕ) (hcone : F.ConeHypothesis)
    (hbound : ∀ s ∈ A.faces, (F.bv s).card ≤ N) :
    Complex.StrongDeformationRetract (F.stage_subset 0) :=
  (F.finiteRetraction hcone N).ambientCongr
    (congrArg Complex.faces (F.stage_eq_of_bound N hbound))

/-- Propositional statement of the abstract theorem. -/
theorem nonempty_strongDeformationRetraction (N : ℕ) (hcone : F.ConeHypothesis)
    (hbound : ∀ s ∈ A.faces, (F.bv s).card ≤ N) :
    Nonempty (Complex.StrongDeformationRetract (F.stage_subset 0)) :=
  ⟨F.strongDeformationRetraction N hcone hbound⟩

/-- The abstract theorem with the numerical bound used in genus two. -/
def twelveStepRetraction (hcone : F.ConeHypothesis)
    (hbound : ∀ s ∈ A.faces, (F.bv s).card ≤ 12) :
    Complex.StrongDeformationRetract (F.stage_subset 0) :=
  F.strongDeformationRetraction 12 hcone hbound

/-- The homotopy equivalence is a conclusion, never an input hypothesis. -/
def homotopyEquiv (N : ℕ) (hcone : F.ConeHypothesis)
    (hbound : ∀ s ∈ A.faces, (F.bv s).card ≤ N) :
    A.Realization ≃ₕ (F.stage 0).Realization :=
  (F.strongDeformationRetraction N hcone hbound).homotopyEquiv

/-- The closing argument: a contractible ambient realization has a contractible
good subcomplex, without homology or a Whitehead argument. -/
theorem good_contractible (N : ℕ) (hcone : F.ConeHypothesis)
    (hbound : ∀ s ∈ A.faces, (F.bv s).card ≤ N)
    [ContractibleSpace A.Realization] : ContractibleSpace (F.stage 0).Realization :=
  (F.strongDeformationRetraction N hcone hbound).target_contractible

end Topo.BadFiltration
