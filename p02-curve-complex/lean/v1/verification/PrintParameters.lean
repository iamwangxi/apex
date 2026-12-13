import Topo.CurveComplexContractibilityStandard
import Topo.BasedLoopIsotopySplit
set_option pp.proofs false
set_option pp.piBinderNames true
set_option format.width 100
-- Current main parameter declarations.
#print Topo.ClassicalInputs.RelativeTameness
#print Topo.ClassicalInputs.PLRegularNeighborhood
#print Topo.ClassicalInputs.PlanarComplementTheorem
#print Topo.ClassicalInputs.JordanSchoenflies
#print Topo.ClassicalInputs.ArcNonseparation
#print Topo.ClassicalInputs.InteriorEndpointIsotopy
#print Topo.ClassicalInputs.BasedLoopIsotopySplit
#print Topo.ClassicalInputs.MixedEndpointIsotopy
#print Topo.TwoPointDiskTwist.DiskArcStraightening
#print Topo.TwoPointDiskTwist.TwoStrandBraidGeneration
#print Topo.ClassicalInputs.DiskPointTransport
#print Topo.ClassicalInputs.GraphGeneralPosition
#print Topo.ClassicalInputs.BigonCriterion
#print Topo.ClassicalInputs.BigonSurgeryWithSpectators
#print Topo.GenusTwoCoverInputs.ConeCompatibleCoverExists
#print Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting
#print Topo.GenusTwoCoverInputs.SymmetricMappingClasses
#print Topo.GenusTwoCoverInputs.ChangeCoordinates
#print Topo.GenusTwoCoverInputs.BirmanHilden
#print Topo.LiftReverseAdjacency.DisjointPairCoordinates
#print Topo.LiftReverseAdjacency.CrossingPairCoordinates
#print Topo.TwistClassical.EquivariantCollar
#print Topo.TwistClassical.TwistComparison
#print Topo.TwoPointDiskTwist.HalfTwistSquareNormalForm
#print Topo.TwoPointDiskTwist.NonzeroDehnTwistPowerRigidity
#print Topo.GenusTwoInputs.GeneralPosition
#print Topo.GenusTwoInputs.SeparatingParity
#print Topo.GenusTwoInputs.SeparatingCut
#print Topo.GenusTwoInputs.AnnulusIsotopy
#print Topo.GenusTwoInputs.TorusDichotomy
#print Topo.GenusTwoInputs.IncompressibleEssential
#print Topo.GenusTwoInputs.BigonCriterion
#print Topo.GenusTwoInputs.ClosedCurveBaer
#print Topo.StandardSubsurfaceCurves.DiskSchoenflies
#print Topo.StandardSubsurfaceCurves.BoundaryPreservation
#print Topo.StandardSubsurfaceCurves.InteriorGeneralPosition
#print Topo.StandardSubsurfaceCurves.InteriorBigonCriterion
#print Topo.StandardSubsurfaceCurves.AnnulusCircleClassification
#print Topo.StandardSubsurfaceCurves.DisjointIsotopicAnnulus
#print Topo.StandardSubsurfaceCurves.InteriorCurveBaer
#print Topo.StandardSubsurfaceCurves.ParallelCopy
#print Topo.GenusTwoInputs.TorusSlopes
-- Superseded intermediate loop and filling interfaces.
#print Topo.ClassicalInputs.BasedLoopIsotopy
#print Topo.ConditionalCurveContractibility.SameBaseLoopFillings
#print Topo.RealRibbon.Certificate.LoopFillings
#check @Topo.CurveComplexContractibility.genus_two_contractible
-- Complete standard sphere-retraction type.
#check @Topo.CurveComplexContractibility.real_strongDeformationRetraction_X_standard
