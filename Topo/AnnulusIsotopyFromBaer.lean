import Topo.SubsurfaceCurveGeometry

/-! Annulus isotopy follows from the retained closed-surface Baer input. -/

namespace Topo.AnnulusIsotopyFromBaer

/-- An embedded annulus gives free homotopy of its end circles, so the
closed-surface Baer input supplies the required ambient isotopy. -/
theorem annulusIsotopy_of_closedCurveBaer
    (curveE : GenusTwoInputs.ClosedCurveBaer) :
    GenusTwoInputs.AnnulusIsotopy := by
  intro c d hann
  exact curveE c d (StandardSubsurfaceCurves.annulus_freeHomotopic hann)

end Topo.AnnulusIsotopyFromBaer
