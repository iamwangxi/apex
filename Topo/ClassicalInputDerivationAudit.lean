import Topo.UnbranchedCoverHomotopyLifting
import Topo.AnnulusIsotopyFromBaer

/-! Reproducible type and kernel dependency audit of the two derived inputs. -/

set_option pp.proofs false
set_option pp.fullNames true

#check @Topo.UnbranchedCoverHomotopyLifting.coveringOn_markComplement
#check @Topo.UnbranchedCoverHomotopyLifting.unbranchedProjection_isCoveringMap
#print Topo.UnbranchedCoverHomotopyLifting.unbranchedHomotopyLifting
#print Topo.AnnulusIsotopyFromBaer.annulusIsotopy_of_closedCurveBaer

#print Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting
#print Topo.GenusTwoInputs.AnnulusIsotopy
#print Topo.GenusTwoInputs.ClosedCurveBaer

#print axioms Topo.UnbranchedCoverHomotopyLifting.coveringOn_markComplement
#print axioms Topo.UnbranchedCoverHomotopyLifting.unbranchedProjection_isCoveringMap
#print axioms Topo.UnbranchedCoverHomotopyLifting.unbranchedHomotopyLifting
#print axioms Topo.AnnulusIsotopyFromBaer.annulusIsotopy_of_closedCurveBaer
#print axioms Topo.StandardSubsurfaceCurves.annulus_freeHomotopic
