import Topo.CurveComplexContractibilityStandard
import Topo.StatementVerification
import Topo.StratifiedRetraction
import Topo.SphereRibbonBridge
import Topo.DiskConeBridge
import Topo.DiskSimpleArcClasses
import Topo.CurveContractibilityAssembly
import Topo.ClassicalCurveContractibilityAssembly
import Topo.CurveComplexContractibilityAssembly
import Topo.LegalArcRetraction
import Topo.CurveComplexContractibilityStandard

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
      ``Topo.CurveComplexContractibility.real_strongDeformationRetraction_X_standard,
      ``Topo.CurveComplexContractibility.genus_two_contractible,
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
      ``Topo.CurveComplexContractibility.real_nonempty_strongDeformationRetraction_X] do
    let info ← getConstInfo name
    let type ← liftTermElabM do whnf info.type
    let rendered ← liftTermElabM do ppExpr type
    let record := Json.mkObj [("name", toJson name.toString), ("type", toJson rendered.pretty)]
    logInfo s!"CCREL_TYPE {record.compress}"
