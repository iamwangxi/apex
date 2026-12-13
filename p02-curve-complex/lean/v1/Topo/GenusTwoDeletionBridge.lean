import Topo.SeparatingLink

/-! The exact FareyAndDeletion theorem68 arguments, derived from individual geometric
inputs. No hsep or hlink is passed in as another unproved surface theorem. -/
noncomputable section
open Set Topology

namespace Topo.GenusTwoInputs
open SurfaceCurves GenusTwo

def farey_links (hG : GeneralPosition) (hP : SeparatingParity) (hC : SeparatingCut)
    (hA : AnnulusIsotopy) (hT : TorusDichotomy) (hI : IncompressibleEssential)
    (hL : IncompressibleIsotopy) (hN : SubsurfaceIntersection) (S : TorusSlopes) :
    ∀ x (_hx : x ∈ GenusTwo.Sep) (hv : {x} ∈ K.faces),
      Topo.Complex.SimplicialEquiv (K.link x hv)
        (Topo.Farey.complex.join Topo.Farey.complex) := by
  intro x hx hv
  let a := Classical.choose (exists_representative x)
  have ha : classOf a = x := Classical.choose_spec (exists_representative x)
  have hsa : Separates a.1 := by
    change Separating x at hx
    simpa only [← ha, separating_classOf] using hx
  let D := Classical.choice (hC a hsa)
  have e := D.fareyLink hG hP hA hT hI hL hN hsa S
  simpa only [ha] using e

/-- The surface instance of Theorem 6.8, conditional on nine named
classical ingredients. The slope equivalence is data, not an additional
kernel assumption; all proofs remain explicit parameters. -/
def theorem68_from_classical (hG : GeneralPosition) (hP : SeparatingParity)
    (hC : SeparatingCut) (hA : AnnulusIsotopy) (hT : TorusDichotomy)
    (hI : IncompressibleEssential) (hL : IncompressibleIsotopy)
    (hN : SubsurfaceIntersection) (S : TorusSlopes) :
    Topo.Complex.StrongDeformationRetract (K.deletion_subset GenusTwo.Sep) :=
  Topo.Complex.theorem68 K GenusTwo.Sep (separating_independent hG hP hC hT hA)
    (farey_links hG hP hC hA hT hI hL hN S)

end Topo.GenusTwoInputs
