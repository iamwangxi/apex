import Topo.OctagonOrientationPreserving
import Topo.OctagonStandardCWComplex
import Topo.ArcComplexDimension
import Topo.CappedTorusBridgeSingle
import Topo.SurgerySpecifications
import Topo.LoopCrossingPush
import Topo.NonloopCrossingPush
import Topo.JointMinimalPositionJointPosition
import Topo.CurveComplexMain
import Topo.CappedTorusBridgeRepresent
import Topo.StatementVerification
import Topo.StratifiedRetraction
import Topo.SphereRibbonBridge
import Topo.DiskConeBridge
import Topo.DiskSimpleArcClasses
import Topo.CurveContractibilityAssembly
import Topo.ClassicalCurveContractibilityAssembly
import Topo.CurveComplexContractibilityAssembly
import Topo.LegalArcRetraction
import Topo.CurveComplexMain

/-! Machine-readable complete release API types. -/
set_option pp.proofs true
set_option pp.funBinderTypes true
set_option pp.piBinderNames true
set_option format.width 100
open Lean Elab Command Meta in
run_cmd do
  for name in [``CurveCoreVerification.independentDeletion_verified,
      ``CurveCoreVerification.joinContractible_verified,
      ``CurveCoreVerification.fareyContractible_verified,
      ``CurveCoreVerification.puncturedDiskClassification_verified,
      ``CurveCoreVerification.ribbonBudget_verified,
      ``Topo.BadFiltration.nonempty_strongDeformationRetraction,
      ``Topo.BadFiltration.twelveStepRetraction,
      ``Topo.BadFiltration.good_contractible,
      ``Topo.Budget.Map.budget,
      ``Topo.Budget.Map.used_le_four,
      ``Topo.Budget.budget_for_stratum,
      ``Topo.DiskArc.Geometry.puncturedDisk_class_equiv,
      ``Topo.DiskArc.Geometry.simpleSpokeClass_equiv,
      ``Topo.DiskArc.Geometry.simpleCore_class_unique,
      ``Topo.DiskArc.Geometry.simpleSpoke_core_disjoint,
      ``Topo.Farey.contractible,
      ``Topo.Complex.contractible_join,
      ``Topo.Complex.strongDeformationRetract_deletion,
      ``Topo.Complex.theorem68,
      ``Topo.DiskArc.Chart.cone,
      ``Topo.Budget.coneHypothesis_of_disk_charts,
      ``Topo.ClassicalInputs.tame_system,
      ``Topo.ClassicalInputs.face_arcSystem,
      ``Topo.ClassicalInputs.DiskInteriorEndpointIsotopy.global,
      ``Topo.RealRibbon.construct,
      ``Topo.RealRibbon.Certificate.model_structure,
      ``Topo.RealRibbon.Certificate.fullDictionary,
      ``Topo.RealRibbon.Certificate.emptyDictionary,
      ``Topo.RealRibbon.Certificate.dictionary_all_subsingleton,
      ``Topo.RealRibbon.Certificate.active_carriers_cover,
      ``Topo.AmbientIsotopy.extendByIdentity,
      ``Topo.ConditionalCurveContractibility.real_strongDeformationRetraction_X,
      ``Topo.ConditionalCurveContractibility.genus_two_contractible,
      ``Topo.ConditionalCurveContractibility.real_strongDeformationRetraction_Y0,
      ``Topo.ConditionalCurveContractibility.real_nonempty_strongDeformationRetraction_X,
      ``Topo.ConditionalCurveContractibility.X_contractible_of_A,
      ``Topo.ConditionalCurveContractibility.conditional_contractibility_chain,
      ``Topo.ConditionalCurveContractibility.real_budget_for_layer,
      ``Topo.ConditionalCurveContractibility.real_coneHypothesis,
      ``Topo.ConditionalCurveContractibility.face_card_le_1920,
      ``Topo.ConditionalCurveContractibility.bad_card_le_1920,
      ``Topo.CurveComplexMain.strongDeformationRetraction_X,
      ``Topo.CurveComplexMain.genus_two_contractible,
      ``Topo.CurveComplexContractibility.conditional_contractibility_chain_direct,
      ``Topo.ClassicalCurveContractibility.proposition61_of_classical,
      ``Topo.ClassicalCurveContractibility.actualVertexEquiv,
      ``Topo.CurveComplexContractibility.genus_two_contractible_direct,
      ``Topo.CurveComplexContractibility.real_strongDeformationRetraction_X,
      ``Topo.OpenEdgeFlatness.openEdgeLocalFlatness,
      ``Topo.TwoPointDiskTwist.diskInteriorEndpointIsotopy_of_schoenflies_braid,
      ``Topo.TwoPointDiskTwist.halfTwistRigidity_of_square_power_schoenflies_braid,
      ``Topo.StandardSubsurfaceCurves.incompressibleIsotopy_of_bigon_annulus,
      ``Topo.StandardSubsurfaceCurves.subsurfaceIntersection_of_bigon,
      ``Topo.ClassicalCurveContractibility.genus_two_contractible_of_classical,
      ``Topo.ClassicalCurveContractibility.conditional_contractibility_chain_of_classical,
      ``Topo.CurveComplexContractibility.real_budget_for_layer,
      ``Topo.CurveComplexContractibility.real_coneHypothesis,
      ``Topo.CurveComplexContractibility.face_card_le_1920,
      ``Topo.CurveComplexContractibility.bad_card_le_1920,
      ``Topo.CurveComplexContractibility.real_strongDeformationRetraction_Y0,
      ``Topo.CurveComplexContractibility.real_nonempty_strongDeformationRetraction_X,
      ``Topo.CurveComplexContractibility.genus_two_contractible,
      ``Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus_single,
      ``Topo.CappedTorusBridge.torusSlopes_of_closedTorus,
      ``Topo.CappedTorusBridge.torusSlopes_nonempty_of_closedTorus,
      ``Topo.CappedTorusBridge.closedEquiv,
      ``Topo.CappedTorusBridge.intersection_closed_eq,
      ``Topo.CappedTorusBridge.exists_representative_avoiding_disk,
      ``Topo.CappedTorusBridge.closedTorusCurveBaer_of_H,
      ``Topo.CappedTorusBridge.closedTorusSlopes_of_H,
      ``Topo.CappedTorusModel.CappedPolygon.standardHomeomorph,
      ``Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus,
      ``Topo.PLBigonSurgery.bigonSurgeryWithSpectators_of_classical,
      ``Topo.MarkedSphere.SurgerySpecifications.contractible_of_specs,
      ``Topo.MarkedSphere.SurgerySpecifications.loopcrossingpush_proved,
      ``Topo.MarkedSphere.SurgerySpecifications.nonloopcrossingpush_proved,
      ``Topo.MarkedSphere.JointMinimalPosition.joint_minimal_representatives,
      ``Topo.CurveComplexMain.hatcher_contractible,
      ``Topo.MarkedSphere.SurgerySpecifications.nonloopdiskside_proved,
      ``Topo.MarkedSphere.ArcSurgerySideTaskMatching.wholeIntervalMatching_proved,
      ``Topo.MarkedSphere.ArcSurgerySideSplit.initialCrossingPrefix_proved,
      ``Topo.MarkedSphere.ArcSurgerySideSplit.oldArcBoundary_proved,
      ``Topo.CurveComplexTextbook.genus_two_contractible_of_closed_torus_and_surgery,
      ``Topo.CurveComplexClassical.hatcher_contractible_of_disk_side,
      ``Topo.CurveComplexClassical.genus_two_contractible_of_disk_side,
      ``Topo.CurveComplexClassical.genus_two_contractible,
      ``Topo.DiskAlexanderScaling.diskAlexander,
      ``Topo.UnbranchedCoverHomotopyLifting.unbranchedHomotopyLifting,
      ``Topo.AnnulusIsotopyFromBaer.annulusIsotopy_of_closedCurveBaer,
      ``Topo.DiskSchoenfliesFromSphere.diskSchoenflies_of_jordan,
      ``Topo.CappedBoundaryPreservation.boundaryPreservation_of_jordan,
      ``Topo.GenusTwo.AnalyticTransitions.spaceAnalyticManifold,
      ``Topo.GenusTwo.AnalyticTransitions.conformalAtlas_transition_real_det_pos,
      ``Topo.GenusTwo.CWCertification.spaceCWComplex,
      ``Topo.GenusTwo.CWCertification.standardCW_cell_counts,
      ``Topo.GenusTwo.OctagonCells.finiteCellDecomposition,
      ``Topo.GenusTwo.OctagonCells.eulerCharacteristic_eq,
      ``Topo.ArcFaceSharpBound.face_card_le_twelve,
      ``Topo.OctahedralTwelveArcFace.arcComplex_maximum_face_size,
      ``Topo.ArcComplexDimension.X_maximum_face_size,
      ``Topo.ArcComplexDimension.maximal_iff_triangulation,
      ``Topo.ArcComplexDimension.maximal_face_card_eq_twelve,
      ``Topo.CurveComplexMain.genus_two_contractible_of_homeomorph,
      ``Topo.ArcFaceSharpBound.stage_twelve_eq_arcComplex] do
    let info ← getConstInfo name
    let type ← liftTermElabM do whnf info.type
    let rendered ← liftTermElabM do ppExpr type
    let record := Json.mkObj [("name", toJson name.toString), ("type", toJson rendered.pretty)]
    logInfo s!"CCREL_TYPE {record.compress}"
