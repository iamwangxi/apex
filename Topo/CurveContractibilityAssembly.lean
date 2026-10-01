import Topo.RealArcCone
import Topo.ArcComplexUniformBound
import Topo.GenusTwoSurfaceRegularity

/-! Final assembly on the genuine six-marked sphere and genus-two polygon.
Every unproved input is a separate named parameter. -/
noncomputable section
open Set Topology Classical
namespace Topo.ConditionalCurveContractibility
open MarkedSphere ClassicalInputs RealRibbon
attribute [local instance] Classical.propDecidable

/-- StratifiedContraction on the real filtration, with the uniform bound proved above. -/
def real_strongDeformationRetraction_Y0
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (fill : SameBaseLoopFillings) :
    Complex.StrongDeformationRetract (badFiltration.stage_subset 0) :=
  badFiltration.strongDeformationRetraction 1920
    (real_coneHypothesis c1 c1r c3 c1e c2a c2b c4i c4l c4m c4d c5e c5g c5c c5s fill)
    (bad_card_le_1920 c1 c1r c3 c1e c2a c4i c4l fill)

theorem real_nonempty_strongDeformationRetraction_Y0
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (fill : SameBaseLoopFillings) :
    Nonempty (Complex.StrongDeformationRetract (badFiltration.stage_subset 0)) :=
  ⟨real_strongDeformationRetraction_Y0
    c1 c1r c3 c1e c2a c2b c4i c4l c4m c4d c5e c5g c5c c5s fill⟩

theorem X_subset_A (c1 : RelativeTameness) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators) : X.faces ⊆ A.faces := by
  rw [← stage_zero_eq_X c1 c5g c5c c5s]
  exact badFiltration.stage_subset 0

def targetCongr {V : Type*} {L L' K : Complex V} {hLK : L.faces ⊆ K.faces}
    (D : Complex.StrongDeformationRetract hLK) (he : L = L')
    (hL'K : L'.faces ⊆ K.faces) : Complex.StrongDeformationRetract hL'K := by
  subst L'
  exact D

/-- Transport the TARGET complex along equality, retaining the natural
inclusion and its strong relative fixed-point condition. -/
def real_strongDeformationRetraction_X
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (fill : SameBaseLoopFillings) :
    Complex.StrongDeformationRetract (X_subset_A c1 c5g c5c c5s) := by
  have hz := stage_zero_eq_X c1 c5g c5c c5s
  let D := real_strongDeformationRetraction_Y0
    c1 c1r c3 c1e c2a c2b c4i c4l c4m c4d c5e c5g c5c c5s fill
  exact targetCongr D hz (X_subset_A c1 c5g c5c c5s)

theorem real_nonempty_strongDeformationRetraction_X
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (fill : SameBaseLoopFillings) :
    Nonempty (Complex.StrongDeformationRetract (X_subset_A c1 c5g c5c c5s)) :=
  ⟨real_strongDeformationRetraction_X
    c1 c1r c3 c1e c2a c2b c4i c4l c4m c4d c5e c5g c5c c5s fill⟩

/-- Hatcher here is explicitly about THIS A and THIS realization. -/
theorem X_contractible_of_A
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (fill : SameBaseLoopFillings) (hHatcher : ContractibleSpace A.Realization) :
    ContractibleSpace X.Realization := by
  letI := hHatcher
  exact (real_strongDeformationRetraction_X
    c1 c1r c3 c1e c2a c2b c4i c4l c4m c4d c5e c5g c5c c5s fill).target_contractible

/-- Named paper input: Proposition 6.1 has NOT been proved in this integration.
It is the actual simplicial isomorphism, not an assumed topological conclusion. -/
abbrev Proposition61 := Complex.SimplicialEquiv X GenusTwo.KPrime

/-- Conditional whole chain, with individual sphere and curve classical inputs,
Hatcher and Proposition 6.1, and the one outstanding RealRibbonLegality construction. -/
theorem conditional_contractibility_chain
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (fill : SameBaseLoopFillings)
    (proposition61 : Proposition61) (hHatcher : ContractibleSpace A.Realization)
    (curveG : GenusTwoInputs.GeneralPosition) (curveP : GenusTwoInputs.SeparatingParity)
    (curveC : GenusTwoInputs.SeparatingCut) (curveA : GenusTwoInputs.AnnulusIsotopy)
    (curveT : GenusTwoInputs.TorusDichotomy) (curveI : GenusTwoInputs.IncompressibleEssential)
    (curveL : GenusTwoInputs.IncompressibleIsotopy)
    (curveN : GenusTwoInputs.SubsurfaceIntersection) (curveS : GenusTwoInputs.TorusSlopes) :
    ContractibleSpace X.Realization ∧ ContractibleSpace GenusTwo.KPrime.Realization ∧
      ContractibleSpace GenusTwo.K.Realization := by
  letI : ContractibleSpace X.Realization := X_contractible_of_A
    c1 c1r c3 c1e c2a c2b c4i c4l c4m c4d c5e c5g c5c c5s fill hHatcher
  letI : ContractibleSpace GenusTwo.KPrime.Realization :=
    proposition61.realizationHomeomorph.symm.contractibleSpace
  letI : ContractibleSpace (GenusTwo.K.deletion GenusTwo.Sep).Realization := by
    change ContractibleSpace GenusTwo.KPrime.Realization
    infer_instance
  have hk : ContractibleSpace GenusTwo.K.Realization :=
    (GenusTwoInputs.theorem68_from_classical
      curveG curveP curveC curveA curveT curveI curveL curveN curveS).contractible
  exact ⟨inferInstance, inferInstance, hk⟩

/-- Conditional contractibility of the fixed genus-two C₁ in the retained
26-input interface. No parameter directly supplies Budget, Cone, simultaneous
realization, a uniform bound, the separating-link/join conclusion, or
contractibility of K. Proposition 6.1 and current-A contractibility are explicit
premises here. C4d and curve L/N/S geometric content, as well as the dictionary
content within Proposition 6.1, must not be inferred to be unconditional from this assembly. -/
theorem genus_two_contractible
    (c1 : RelativeTameness) (c1r : PLRegularNeighborhood)
    (c3 : PlanarComplementTheorem) (c1e : OpenEdgeLocalFlatnessTheorem)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation)
    (c4i : InteriorEndpointIsotopy) (c4l : BasedLoopIsotopy)
    (c4m : MixedEndpointIsotopy) (c4d : DiskInteriorEndpointIsotopy)
    (c5e : DiskPointTransport) (c5g : GraphGeneralPosition)
    (c5c : BigonCriterion) (c5s : BigonSurgeryWithSpectators)
    (fill : SameBaseLoopFillings)
    (proposition61 : Proposition61) (hHatcher : ContractibleSpace A.Realization)
    (curveG : GenusTwoInputs.GeneralPosition) (curveP : GenusTwoInputs.SeparatingParity)
    (curveC : GenusTwoInputs.SeparatingCut) (curveA : GenusTwoInputs.AnnulusIsotopy)
    (curveT : GenusTwoInputs.TorusDichotomy) (curveI : GenusTwoInputs.IncompressibleEssential)
    (curveL : GenusTwoInputs.IncompressibleIsotopy)
    (curveN : GenusTwoInputs.SubsurfaceIntersection) (curveS : GenusTwoInputs.TorusSlopes) :
    ContractibleSpace GenusTwo.K.Realization :=
  (conditional_contractibility_chain c1 c1r c3 c1e c2a c2b c4i c4l c4m c4d c5e
    c5g c5c c5s fill proposition61 hHatcher
    curveG curveP curveC curveA curveT curveI curveL curveN curveS).2.2

end Topo.ConditionalCurveContractibility
