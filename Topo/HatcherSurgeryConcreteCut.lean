import Topo.HatcherSurgeryConcreteStep
import Topo.HatcherSurgeryTranslatedRow

/-! The concrete positive example also enters the genuine JointMinimalPosition first-cut
pipeline. Equality of its chosen candidate class with a raw branch class is
not asserted by this module. -/

noncomputable section
open Set Topology
attribute [local instance] Classical.propDecidable

namespace Topo.MarkedSphere.HatcherSurgery.Concrete
open ClassicalInputs FiniteSurgeryChain JointMinimalPosition Complex.FiniteSurgeryChain
local instance (priority := 10000) : DecidableEq Vertex := Classical.decEq Vertex

theorem sourceLabels (c2a : JordanSchoenflies) :
    finiteLabels (sourceComplex c2a) (sourceComplex_finite c2a) = {classOf (old c2a)} := by
  ext v
  rw [mem_finiteLabels_iff]
  change (({v} : Finset Vertex) ⊆ {classOf (old c2a)}) ↔
    v ∈ ({classOf (old c2a)} : Finset Vertex)
  simp

theorem concrete_complexity_positive (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation) :
    0 < finiteComplexity ht hg (base c2b) (sourceComplex c2a) (sourceComplex_finite c2a)
      (inclusionMap c2a) := by
  change 0 < ∑ v ∈ finiteLabels (sourceComplex c2a) (sourceComplex_finite c2a),
    crossingRank ht hg (base c2b) ((inclusionMap c2a).toFun v)
  rw [sourceLabels, Finset.sum_singleton]
  exact old_rank_positive ht hg hc hs c2a c2b

theorem concrete_first_cut (ht : RelativeTameness) (hg : GraphGeneralPosition)
    (hc : BigonCriterion) (hs : BigonSurgeryWithSpectators)
    (ci : InteriorEndpointIsotopy) (cl : BasedLoopIsotopySplit)
    (hm : FiniteSimultaneousMinimalPosition)
    (c2a : JordanSchoenflies) (c2b : ArcNonseparation) :
    Nonempty (FiniteFirstCut ht hg (base c2b) (sourceComplex c2a) (sourceComplex_finite c2a)
      (inclusionMap c2a) betaWitness) :=
  exists_finiteFirstCut ht hg ci cl hm c2b (base c2b) betaWitness
    (sourceComplex c2a) (sourceComplex_finite c2a) (inclusionMap c2a)
    (concrete_complexity_positive ht hg hc hs c2a c2b)

end Topo.MarkedSphere.HatcherSurgery.Concrete
