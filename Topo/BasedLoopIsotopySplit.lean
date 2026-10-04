import Topo.LoopCircleCoordinates

/-! C4l with its zero and nonzero cases exposed. The zero case is the
embedded-null-circle disk theorem; the nonzero case is based homotopy to isotopy.
These are explicit classical proof parameters, not kernel assumptions. -/

noncomputable section
open Set Topology

namespace Topo.ClassicalInputs
open MarkedSphere

def BasedCircleNullhomotopy {Z : Set Space} (a : CircleWitness Z) : Prop :=
  ∃ h : C(Circle × unitInterval, Space),
    (∀ z, h (z, 0) = a.param z) ∧
    (∀ z, h (z, 1) = a.param 1) ∧
    (∀ t, h (1, t) = a.param 1) ∧
    ∀ z t, h (z, t) ∉ marks \ {mark a.base}

/-- Correctly separate the null class, which bounds an unmarked disk, from
the nonzero based class. Essentiality excludes the former by Definition 2.3. -/
structure BasedLoopIsotopySplit : Prop where
  zero_disk : ∀ (Z : Set Space) (a : CircleWitness Z),
    BasedCircleNullhomotopy a → Nonempty (DiscSeparation Z)
  nonzero_isotopy : ∀ (Z Z' : Set Space) (a : CircleWitness Z) (b : CircleWitness Z'),
    a.base = b.base → ¬ BasedCircleNullhomotopy a →
    BasedCircleHomotopy a b Set.univ → AmbientIsotopic marks Z Z'

theorem BasedLoopIsotopySplit.essential_nonzero (c4l : BasedLoopIsotopySplit)
    {Z : Set Space} (a : CircleWitness Z) (he : MarkedSphere.Essential Z) :
    ¬ BasedCircleNullhomotopy a := fun h ↦ he (c4l.zero_disk Z a h)

theorem BasedLoopIsotopySplit.isotopic_of_essential (c4l : BasedLoopIsotopySplit)
    {Z Z' : Set Space} (a : CircleWitness Z) (b : CircleWitness Z')
    (hb : a.base = b.base) (he : MarkedSphere.Essential Z)
    (H : BasedCircleHomotopy a b Set.univ) : AmbientIsotopic marks Z Z' :=
  c4l.nonzero_isotopy Z Z' a b hb (c4l.essential_nonzero a he) H

end Topo.ClassicalInputs
