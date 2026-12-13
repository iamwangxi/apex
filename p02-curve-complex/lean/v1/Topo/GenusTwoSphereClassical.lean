import Topo.ClassicalInputs
import Topo.GenusTwoSphereComplex

/-! Reuse ONLY the independently reviewed true ClassicalSurfaceInputs propositions needed for
the topological cover route. Importing definitions supplies no proofs.
The three rejected ClassicalSurfaceInputs specifications are not part of this interface.
-/
namespace Topo.GenusTwoSphereClassical

def Tameness : Prop := ClassicalInputs.RelativeTameness
def Jordan : Prop := ClassicalInputs.JordanSchoenflies
def ArcComplement : Prop := ClassicalInputs.ArcNonseparation
def PairPosition : Prop := ClassicalInputs.PairGeneralPosition
def CancelBigon : Prop := ClassicalInputs.BigonCancellation

end Topo.GenusTwoSphereClassical
