#!/usr/bin/env python3
"""Offline release verification using Python's standard library and Lake/Lean.

No Git metadata, shell, cache downloader, or other command-line utility is used.
The dependency packages and pinned toolchain must already be installed.
"""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time
sys.dont_write_bytecode = True
from lean_scan import lean_code, check_source


ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "verification" / "results"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BEGIN = "<!-- BEGIN MACHINE-CHECKED TYPES -->"
END = "<!-- END MACHINE-CHECKED TYPES -->"
FROZEN_FILES = {'.github/workflows/ci.yml', 'Statements.lean', 'Topo.lean', 'Topo/AnnularTwistModel.lean', 'Topo/ArcComplexUniformBound.lean', 'Topo/ArcCrossingControl.lean', 'Topo/ArcCrossingMeasure.lean', 'Topo/ArcCurveFlagEquivalence.lean', 'Topo/ArcCurveSimplicialEquivalence.lean', 'Topo/ArcCurveVertexEquivalence.lean', 'Topo/ArcFiniteRealization.lean', 'Topo/Audit.lean', 'Topo/BadFiltration.lean', 'Topo/BasedLoopIsotopySplit.lean', 'Topo/Basic.lean', 'Topo/BlockGluing.lean', 'Topo/BranchPointIsotopyExtension.lean', 'Topo/BranchRadialNormalization.lean', 'Topo/BranchRadialNormalizationAudit.lean', 'Topo/BranchRadialNormalizationBranchNormalization.lean', 'Topo/BranchRadialNormalizationChart.lean', 'Topo/BranchRadialNormalizationConeChart.lean', 'Topo/BranchRadialNormalizationExamples.lean', 'Topo/BranchRadialNormalizationFiniteFan.lean', 'Topo/BranchRadialNormalizationIsolation.lean', 'Topo/BranchRadialNormalizationNormalization.lean', 'Topo/BranchRadialNormalizationOctahedralSegments.lean', 'Topo/BranchRadialNormalizationPLDirections.lean', 'Topo/BranchRadialNormalizationPLGerm.lean', 'Topo/BranchRadialNormalizationPLRoute.lean', 'Topo/BranchRadialNormalizationPLRouteAudit.lean', 'Topo/BranchRadialNormalizationPolar.lean', 'Topo/BranchRadialNormalizationProper.lean', 'Topo/BranchRadialNormalizationRechart.lean', 'Topo/BranchRadialNormalizationRouteScope.lean', 'Topo/BranchRadialNormalizationSphereSanity.lean', 'Topo/BranchRadialNormalizationSquare.lean', 'Topo/BranchRadialNormalizationTangentPolar.lean', 'Topo/BranchedArcDictionary.lean', 'Topo/BranchedArcDictionaryArcClasses.lean', 'Topo/BranchedArcDictionaryAudit.lean', 'Topo/BranchedArcDictionaryCommutingDescent.lean', 'Topo/BranchedArcDictionaryDescent.lean', 'Topo/BranchedArcDictionaryDictionary.lean', 'Topo/BranchedArcDictionaryHalfTwistTransport.lean', 'Topo/BranchedArcDictionaryInjectivityReduction.lean', 'Topo/BranchedArcDictionaryRelative.lean', 'Topo/BranchedArcDictionarySymmetricCollar.lean', 'Topo/BranchedArcDictionaryTransport.lean', 'Topo/BranchedArcDictionaryTwistAudit.lean', 'Topo/BranchedArcDictionaryTwistSanity.lean', 'Topo/BranchedArcLift.lean', 'Topo/BranchedArcLiftArcCircle.lean', 'Topo/BranchedArcLiftAudit.lean', 'Topo/BranchedArcLiftBranchLocal.lean', 'Topo/BranchedArcLiftCircleConnectivity.lean', 'Topo/BranchedArcLiftCircleMonodromy.lean', 'Topo/BranchedArcLiftConnectedCircle.lean', 'Topo/BranchedArcLiftContinuation.lean', 'Topo/BranchedArcLiftContinuationAudit.lean', 'Topo/BranchedArcLiftContinuedResults.lean', 'Topo/BranchedArcLiftCoverTopology.lean', 'Topo/BranchedArcLiftDiskSeparation.lean', 'Topo/BranchedArcLiftDiskSurjectivity.lean', 'Topo/BranchedArcLiftExamples.lean', 'Topo/BranchedArcLiftIntervalLift.lean', 'Topo/BranchedArcLiftLoop.lean', 'Topo/BranchedArcLiftNoRetraction.lean', 'Topo/BranchedArcLiftPlaneInvariance.lean', 'Topo/BranchedArcLiftPreimages.lean', 'Topo/BranchedArcLiftPuncturedDisk.lean', 'Topo/BranchedArcLiftResults.lean', 'Topo/BranchedArcLiftSphereDisk.lean', 'Topo/BranchedArcLiftSurfaceInvariance.lean', 'Topo/BranchedArcLiftWedge.lean', 'Topo/BranchedArcLiftWedgeHomeomorph.lean', 'Topo/BranchedIsotopyLifting.lean', 'Topo/BranchedIsotopyLiftingAudit.lean', 'Topo/BranchedIsotopyLiftingExamples.lean', 'Topo/BudgetBridge.lean', 'Topo/BudgetExamples.lean', 'Topo/BudgetFaces.lean', 'Topo/BudgetFiniteness.lean', 'Topo/BudgetGaps.lean', 'Topo/BudgetModel.lean', 'Topo/BudgetObjects.lean', 'Topo/BudgetRegions.lean', 'Topo/BudgetTheorem.lean', 'Topo/ClassicalCurveContractibility.lean', 'Topo/ClassicalCurveContractibilityAssembly.lean', 'Topo/ClassicalCurveContractibilityAudit.lean', 'Topo/ClassicalInputExamples.lean', 'Topo/ClassicalInputs.lean', 'Topo/ClassicalSurfaceInputs.lean', 'Topo/ClassicalSurfaceInputsAudit.lean', 'Topo/CompactSubcomplex.lean', 'Topo/CompletedRibbonLegality.lean', 'Topo/CompletedRibbonLegalityAudit.lean', 'Topo/ComplexExt.lean', 'Topo/ComposeDeformation.lean', 'Topo/ConditionalCurveContractibility.lean', 'Topo/Cone.lean', 'Topo/ConeAttachment.lean', 'Topo/ConeCompatibleCoverInputs.lean', 'Topo/ConeRelative.lean', 'Topo/ContractibleConeBase.lean', 'Topo/CurveComplexContractibility.lean', 'Topo/CurveComplexContractibilityAssembly.lean', 'Topo/CurveComplexContractibilityAudit.lean', 'Topo/CurveComplexContractibilityStandard.lean', 'Topo/CurveContractibilityAssembly.lean', 'Topo/CurveContractibilityAudit.lean', 'Topo/CurvePairCoordinates.lean', 'Topo/DeformationGluing.lean', 'Topo/DeformationGluingAudit.lean', 'Topo/DeletionExamples.lean', 'Topo/DeletionPushout.lean', 'Topo/DictionaryTwistContinuation.lean', 'Topo/DirectedUnion.lean', 'Topo/DiskArcCertificates.lean', 'Topo/DiskArcModel.lean', 'Topo/DiskArcSemantics.lean', 'Topo/DiskClean.lean', 'Topo/DiskConeBridge.lean', 'Topo/DiskFlag.lean', 'Topo/DiskHomotopyClassification.lean', 'Topo/DiskPatchCoordinates.lean', 'Topo/DiskPatchHomotopy.lean', 'Topo/DiskSimpleArcClasses.lean', 'Topo/DiskStarGeometry.lean', 'Topo/DiskTreeGeometry.lean', 'Topo/DiskTwistGeometry.lean', 'Topo/DiskWindingGeometry.lean', 'Topo/EndpointBadFaces.lean', 'Topo/FaceBoundary.lean', 'Topo/Farey.lean', 'Topo/FareyAndDeletion.lean', 'Topo/FareyAndDeletionAudit.lean', 'Topo/FareyArithmetic.lean', 'Topo/FareyContractible.lean', 'Topo/FareyFinite.lean', 'Topo/FareyLinkRetraction.lean', 'Topo/FareyProjective.lean', 'Topo/FareySlopes.lean', 'Topo/FiltrationConeCriterion.lean', 'Topo/FiltrationIdentities.lean', 'Topo/FiniteContraction.lean', 'Topo/FiniteContractionAudit.lean', 'Topo/FiniteNullContractible.lean', 'Topo/FiniteNullhomotopy.lean', 'Topo/FinitePartitionComponents.lean', 'Topo/FlagSuccessor.lean', 'Topo/GenusTwoClassicalInputs.lean', 'Topo/GenusTwoCoverInputs.lean', 'Topo/GenusTwoCurveAudit.lean', 'Topo/GenusTwoCurveExamples.lean', 'Topo/GenusTwoCurveGeometry.lean', 'Topo/GenusTwoDeletionBridge.lean', 'Topo/GenusTwoPolygon.lean', 'Topo/GenusTwoSphereClassical.lean', 'Topo/GenusTwoSphereComplex.lean', 'Topo/GenusTwoSurfaceAudit.lean', 'Topo/GenusTwoSurfaceRegularity.lean', 'Topo/HalfTwistMarkAction.lean', 'Topo/HalfTwistRigidityProof.lean', 'Topo/IndependentDeletion.lean', 'Topo/InfiniteBlocks.lean', 'Topo/InfiniteSimplexExample.lean', 'Topo/IsotopyExtension.lean', 'Topo/Join.lean', 'Topo/JordanBudgetAssembly.lean', 'Topo/JordanClassChart.lean', 'Topo/JordanDiskCharts.lean', 'Topo/JordanDiskChartsAudit.lean', 'Topo/JordanPatchArcs.lean', 'Topo/JordanPatchCoverage.lean', 'Topo/JordanRegionDisk.lean', 'Topo/JordanWindingTransport.lean', 'Topo/LayerRetraction.lean', 'Topo/LegalArcBudget.lean', 'Topo/LegalArcCone.lean', 'Topo/LegalArcRetraction.lean', 'Topo/LegalArcUniformBound.lean', 'Topo/LiftForwardAdjacency.lean', 'Topo/LiftForwardAdjacencyAudit.lean', 'Topo/LiftForwardAdjacencyClassAdjacency.lean', 'Topo/LiftForwardAdjacencyConeAtlas.lean', 'Topo/LiftForwardAdjacencyEndpoints.lean', 'Topo/LiftForwardAdjacencyExamples.lean', 'Topo/LiftForwardAdjacencyForward.lean', 'Topo/LiftForwardAdjacencySharedEndpoint.lean', 'Topo/LiftReverseAdjacency.lean', 'Topo/LiftReverseAdjacencyAudit.lean', 'Topo/LiftReverseAdjacencyCoverTransport.lean', 'Topo/LiftReverseAdjacencyDictionaryBridge.lean', 'Topo/LiftReverseAdjacencyExamples.lean', 'Topo/LiftReverseAdjacencyMarkedTransport.lean', 'Topo/LiftReverseAdjacencyReverse.lean', 'Topo/LiftReverseAdjacencyStandardPairs.lean', 'Topo/LocalDiskArcs.lean', 'Topo/LocalDiskArcsAudit.lean', 'Topo/LocalDiskArcsExamples.lean', 'Topo/LoopBandCoordinates.lean', 'Topo/LoopBandHomotopy.lean', 'Topo/LoopBandNormalization.lean', 'Topo/LoopCircleCoordinates.lean', 'Topo/LoopFilledSphere.lean', 'Topo/LoopMixedCircuit.lean', 'Topo/LoopMixedSelection.lean', 'Topo/LoopPathAlgebra.lean', 'Topo/LoopRectangle.lean', 'Topo/MarkedMappingClasses.lean', 'Topo/MarkedSphere.lean', 'Topo/MassTransfer.lean', 'Topo/ObjectFaceDegree.lean', 'Topo/ObjectGeometry.lean', 'Topo/OneHoledTorusFarey.lean', 'Topo/OneMarkedJordanDisk.lean', 'Topo/OpenEdgeArcParameters.lean', 'Topo/OpenEdgeCentralChart.lean', 'Topo/OpenEdgeChart.lean', 'Topo/OpenEdgeDictionary.lean', 'Topo/OpenEdgeDictionaryAudit.lean', 'Topo/OpenEdgeFlatness.lean', 'Topo/OpenEdgeFlatnessAssembly.lean', 'Topo/OpenEdgeFlatnessAudit.lean', 'Topo/OpenEdgeLocalFlatness.lean', 'Topo/OpenEdgeLocalFlatnessProof.lean', 'Topo/OpenEdgeSectors.lean', 'Topo/OpenEdgeTwoRays.lean', 'Topo/OpenFinitePunctures.lean', 'Topo/PartitionComponentAudit.lean', 'Topo/PartitionComponentBridge.lean', 'Topo/PolygonBoundary.lean', 'Topo/PolygonCollar.lean', 'Topo/PolygonCoverBridge.lean', 'Topo/PolygonDiskCharts.lean', 'Topo/PolygonEdgeBand.lean', 'Topo/PolygonEdgeChart.lean', 'Topo/PolygonEdgePatch.lean', 'Topo/PolygonHausdorff.lean', 'Topo/PolygonInteriorChart.lean', 'Topo/PolygonRegularity.lean', 'Topo/PolygonRelations.lean', 'Topo/PolygonVertexChart.lean', 'Topo/PolygonVertexInjectivity.lean', 'Topo/PolygonVertexLink.lean', 'Topo/PolygonVertexNeighborhood.lean', 'Topo/PolygonVertexPL.lean', 'Topo/PolygonVertexSectors.lean', 'Topo/PolygonVertexSquare.lean', 'Topo/ProperArcIsotopy.lean', 'Topo/ProperArcIsotopyAudit.lean', 'Topo/PuncturedDiskClassification.lean', 'Topo/RealArcBudget.lean', 'Topo/RealArcCone.lean', 'Topo/RealArcFlagness.lean', 'Topo/RealArcFlagnessAudit.lean', 'Topo/RealLegal.lean', 'Topo/RealObjectPlanarity.lean', 'Topo/RealRibbon.lean', 'Topo/RealRibbonLegality.lean', 'Topo/RealRibbonLegalityAudit.lean', 'Topo/RealRibbonObjects.lean', 'Topo/RealRibbonObjectsAudit.lean', 'Topo/RealizationMap.lean', 'Topo/RelativeCone.lean', 'Topo/RelativeConeAudit.lean', 'Topo/RelativeConeExamples.lean', 'Topo/RelativeConeModel.lean', 'Topo/RelativeConeParameters.lean', 'Topo/RelativeConeRetraction.lean', 'Topo/ReleaseAudit.lean', 'Topo/ReleaseParameterAudit.lean', 'Topo/ReleaseTypes.lean', 'Topo/RibbonArcConnectivity.lean', 'Topo/RibbonAtoms.lean', 'Topo/RibbonBandOrientation.lean', 'Topo/RibbonBudget.lean', 'Topo/RibbonBudgetAudit.lean', 'Topo/RibbonCertificate.lean', 'Topo/RibbonComponentDictionary.lean', 'Topo/RibbonComponentLocal.lean', 'Topo/RibbonComponentTransport.lean', 'Topo/RibbonConnectivity.lean', 'Topo/RibbonDiskDictionary.lean', 'Topo/RibbonDiskEdgeIncidence.lean', 'Topo/RibbonEdgeIncidence.lean', 'Topo/RibbonExamples.lean', 'Topo/RibbonExtremeRegions.lean', 'Topo/RibbonFaceCount.lean', 'Topo/RibbonFrontier.lean', 'Topo/RibbonLegal.lean', 'Topo/RibbonLegalBridge.lean', 'Topo/RibbonLegalGeometry.lean', 'Topo/RibbonLocalNeighborhood.lean', 'Topo/RibbonLoopPiece.lean', 'Topo/RibbonLoopWalk.lean', 'Topo/RibbonParallelExample.lean', 'Topo/RibbonRefinement.lean', 'Topo/RibbonTransport.lean', 'Topo/RibbonVertexAttribution.lean', 'Topo/SeparatingCurveGeometry.lean', 'Topo/SeparatingLink.lean', 'Topo/SeparatingLinkGeometry.lean', 'Topo/SimplexExtension.lean', 'Topo/SimplicialEquiv.lean', 'Topo/SixMarkedSphereArcs.lean', 'Topo/SixMarkedSphereArcsAudit.lean', 'Topo/SkeletalExtension.lean', 'Topo/SphereArcComplex.lean', 'Topo/SphereArcLocalization.lean', 'Topo/SphereArcRealization.lean', 'Topo/SphereArcs.lean', 'Topo/SphereBigon.lean', 'Topo/SphereCompatibility.lean', 'Topo/SphereEndpointModel.lean', 'Topo/SphereEssential.lean', 'Topo/SphereFinitePunctures.lean', 'Topo/SphereGoodLinkFlag.lean', 'Topo/SphereIsotopyFacts.lean', 'Topo/SphereRibbonBridge.lean', 'Topo/SphereRibbonBridgeAudit.lean', 'Topo/SphereSeparationFacts.lean', 'Topo/StandardSubsurfaceAssembly.lean', 'Topo/StandardSubsurfaceAudit.lean', 'Topo/StandardSubsurfaceCurves.lean', 'Topo/StandardTwistInputs.lean', 'Topo/StatementVerification.lean', 'Topo/StratifiedContraction.lean', 'Topo/StratifiedContractionAudit.lean', 'Topo/StratifiedContractionExamples.lean', 'Topo/StratifiedRetraction.lean', 'Topo/StrongDeformation.lean', 'Topo/Subcomplex.lean', 'Topo/SubsurfaceAnnulus.lean', 'Topo/SubsurfaceCurveGeometry.lean', 'Topo/SubsurfaceIntersectionProof.lean', 'Topo/SubsurfaceIsotopyProof.lean', 'Topo/SubsurfaceStandardInputs.lean', 'Topo/SurfaceCurveClasses.lean', 'Topo/TamedOpenEdgeTransport.lean', 'Topo/TwistClassicalInputs.lean', 'Topo/TwistDictionaryInjectivity.lean', 'Topo/TwoArcJordan.lean', 'Topo/TwoMarkedJordanDisk.lean', 'Topo/TwoPointArcRecovery.lean', 'Topo/TwoPointDiskAssembly.lean', 'Topo/TwoPointDiskInputs.lean', 'Topo/TwoPointDiskIsotopy.lean', 'Topo/TwoPointDiskModel.lean', 'Topo/TwoPointDiskTwist.lean', 'Topo/TwoPointDiskTwistAssembly.lean', 'Topo/TwoPointDiskTwistAudit.lean', 'Topo/TwoPointMarkedDisks.lean', 'Topo/WeakJordanChart.lean', 'Topo/WeakRealization.lean', 'lake-manifest.json', 'lakefile.toml', 'lean-toolchain', 'verification/CheckAllDeclarations.lean', 'verification/KernelReplay.lean', 'verification/PrintParameters.lean', 'verification/lean_scan.py', 'verification/main-theorem.json', 'verification/negative_regressions.py', 'verification/public-declarations.json', 'verification/verify.py'}

ENV = os.environ.copy()
ENV["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + ENV.get("PATH", "")


def public_files():
    """Never traverse caches, repository metadata, symlinks, or secret files."""
    for directory, dirs, files in os.walk(ROOT, followlinks=False):
        dirs[:] = sorted(
            d for d in dirs
            if d not in {".git", ".lake", "__pycache__", ".aws", ".agents", ".codex"}
            and Path(directory) / d != RESULTS
            and not (Path(directory) / d).is_symlink()
        )
        for name in sorted(files):
            p = Path(directory) / name
            if name.startswith(".env") or p.is_symlink():
                continue
            yield p


def sanitize(text, temporary=None):
    if temporary:
        text = text.replace(str(temporary), "<temporary-check>")
    text = text.replace(str(ROOT), "<repo>")
    text = text.replace(str(Path.home()), "<home>")
    # Some tools report macOS temporary roots independently of our chosen file.
    return re.sub(r"/(?:private/)?(?:var/folders|tmp)/[^\s:]+", "<temporary-path>", text)


def run_lake(args, log, temporary=None):
    proc = subprocess.run(
        ["lake", *args], cwd=ROOT, env=ENV, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    (RESULTS / log).write_text(sanitize(proc.stdout, temporary), encoding="utf-8")
    if proc.returncode:
        raise RuntimeError(f"lake {' '.join(args[:3])} failed ({proc.returncode}); see {log}")
    return proc.stdout


def json_records(output, marker):
    records = []
    for line in output.splitlines():
        if line.startswith(marker + " "):
            records.append(json.loads(line[len(marker) + 1:]))
    return records


def inventory():
    # Query the elaborated environment, including all exported theorem signatures.
    # Types, not imported module counts or file names, record the actual premises.
    src = r'''import Topo
set_option pp.proofs true
set_option pp.funBinderTypes true
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      let owner := env.header.moduleNames[idx.toNat]!.toString
      if owner == "Statements" || owner == "Topo" || owner.startsWith "Topo." then
        if !name.isInternal then
          let kind := if info.isTheorem then "theorem" else "definition"
          let rendered ← liftTermElabM do ppExpr info.type
          let record := Json.mkObj [("name", toJson name.toString),
            ("module", toJson owner), ("kind", toJson kind),
            ("type", toJson rendered.pretty)]
          logInfo s!"CCREL_DECL {record.compress}"
'''
    with tempfile.TemporaryDirectory(prefix="inventory-", dir=RESULTS) as directory:
        p = Path(directory) / "Inventory.lean"
        p.write_text(src, encoding="utf-8")
        output = run_lake(["env", "lean", str(p)], "inventory.log", p)
    records = sorted(json_records(output, "CCREL_DECL"), key=lambda r: r["name"])
    if not records:
        raise RuntimeError("Lean returned an empty declaration inventory")
    (RESULTS / "declarations.json").write_text(
        json.dumps(records, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    return records


def main():
    RESULTS.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    summary = {"status": "FAIL", "checks": {}, "allowed_axioms": sorted(ALLOWED_AXIOMS)}
    try:
        sources = [p for p in public_files() if p.suffix == ".lean"]
        for p in sources:
            check_source(p.read_text(encoding="utf-8"), str(p.relative_to(ROOT)))
        summary["checks"]["lean_source_scan"] = {"files": len(sources), "status": "PASS", "interpolants_and_normalized_options": True}
        actual_sources = {str(p.relative_to(ROOT)) for p in sources}
        if actual_sources != {name for name in FROZEN_FILES if name.endswith(".lean")}:
            raise RuntimeError("unexpected complete Lean source-file list")
        summary["checks"]["complete_lean_source_freeze"] = {"files": len(actual_sources), "status": "PASS"}
        frozen = json.loads((ROOT / "verification/statements.sha256.json").read_text())
        if set(frozen) != FROZEN_FILES:
            raise RuntimeError("unexpected frozen statement-file list")
        hashes = {}
        for name, expected in frozen.items():
            digest = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
            if digest != expected:
                raise RuntimeError(f"frozen statement hash mismatch: {name}")
            hashes[name] = digest
        imports = re.findall(r"^import\s+(\S+)", lean_code((ROOT / "Statements.lean").read_text(), preserve_literal_terms=False), re.M)
        if not imports or any(not name.startswith("Mathlib.") and name != "Mathlib" for name in imports):
            raise RuntimeError("Statements.lean must import only Mathlib")
        summary["checks"]["frozen_statements_and_classical_specifications"] = hashes
        summary["checks"]["independent_statement_imports"] = "Mathlib only"

        # Every library module, including each audit, must be reachable from Topo.
        reached = set()
        def visit(module):
            if module in reached:
                return
            reached.add(module)
            p = ROOT / (module.replace(".", "/") + ".lean")
            if p.is_file():
                for dep in re.findall(r"^import\s+(\S+)", lean_code(p.read_text(), preserve_literal_terms=False), re.M):
                    if dep == "Statements" or dep.startswith("Topo."):
                        visit(dep)
        visit("Topo")
        modules = {"Topo." + p.stem for p in (ROOT / "Topo").glob("*.lean")}
        if modules - reached:
            raise RuntimeError("modules omitted from default build: " + ", ".join(sorted(modules - reached)))
        summary["checks"]["default_build_coverage"] = len(modules)

        for p in public_files():
            if p.suffix == ".log":
                raise RuntimeError(f"internal release artifact: {p.relative_to(ROOT)}")
            if p.suffix in {".lean", ".md", ".py", ".json", ".toml", ".yml", ".yaml"}:
                if re.search(r"/(?:Users|home)/[^\s/]+/", p.read_text(encoding="utf-8")):
                    raise RuntimeError(f"local absolute path: {p.relative_to(ROOT)}")
        # Numbered integration identifiers must never enter the public source.
        for p in public_files():
            if re.search(r"(?<![A-Za-z0-9])[Tt]\d+[A-Za-z0-9_]*", str(p.relative_to(ROOT))):
                raise RuntimeError("numbered source name: " + str(p.relative_to(ROOT)))
            if p.suffix in {".lean", ".md", ".py", ".json", ".toml", ".yml", ".yaml"}:
                content = p.read_text(encoding="utf-8")
                hits = re.findall(r"\b[Tt]\d+[A-Za-z0-9_]*", content)
                bad = [h for h in hits if h not in {"T1Space", "T2Space", "t2", "t2Space"}]
                if bad or re.search(r"\b[\w-]*" + "RE" + "PORT" + r"[\w.-]*", content):
                    raise RuntimeError("internal identifier/reference: " + str(p.relative_to(ROOT)) + ": " + str(bad[:3]))
        for p in public_files():
            if p.suffix in {".md", ".lean", ".py", ".json", ".toml", ".yml", ".yaml"} and re.search(r"\bR-[A-Z][A-Za-z0-9-]*", p.read_text()):
                raise RuntimeError("internal label in public source: " + str(p.relative_to(ROOT)))
        summary["checks"]["portable_source_paths"] = "PASS"
        from negative_regressions import run as run_negative_regressions
        summary["checks"]["negative_regressions"] = run_negative_regressions(ROOT)

        manifest = json.loads((ROOT / "lake-manifest.json").read_text())
        for package in manifest["packages"]:
            directory = ROOT / manifest["packagesDir"] / package["name"]
            if not (directory / package["configFile"]).is_file():
                raise RuntimeError("dependency is not installed locally: " + package["name"])
        summary["checks"]["installed_dependencies"] = len(manifest["packages"])

        print("Building the complete default targets...", flush=True)
        run_lake(["--no-cache", "build"], "build.log")
        summary["checks"]["lake_build"] = "PASS"
        public = json.loads((ROOT / "verification/public-declarations.json").read_text())
        names = [r["name"] for r in public]
        if len(names) != len(set(names)):
            raise RuntimeError("duplicate public declaration name")

        types = json_records(run_lake(["env", "lean", "Topo/ReleaseTypes.lean"], "types.log"), "CCREL_TYPE")
        if [r["name"] for r in types] != names:
            raise RuntimeError("missing or reordered public type output")
        rendered = "\n\n".join(r["name"] + " :\n" + r["type"] for r in types)
        readme = (ROOT / "README.md").read_text(encoding="utf-8")
        if readme.count(BEGIN) != 1 or readme.count(END) != 1:
            raise RuntimeError("README machine type markers missing or duplicated")
        expected = "\n\n```text\n" + rendered + "\n```\n\n"
        if readme.split(BEGIN, 1)[1].split(END, 1)[0] != expected:
            raise RuntimeError("README machine type block differs from elaborated Lean types")
        (RESULTS / "public-types.json").write_text(json.dumps(types, indent=2, ensure_ascii=False) + "\n")
        summary["checks"]["readme_types"] = len(types)

        parameter_output = run_lake(
            ["env", "lean", "verification/PrintParameters.lean"], "parameters.log"
        ).strip()
        parameter_doc = (ROOT / "docs/PARAMETER-TYPES.md").read_text(encoding="utf-8")
        if parameter_doc.split("```text\n", 1)[1].split("\n```", 1)[0] != parameter_output:
            raise RuntimeError("parameter definitions differ from Lean's machine printout")
        summary["checks"]["parameter_definitions"] = "PASS"

        parameter_audit = json_records(run_lake(["env", "lean", "Topo/ReleaseParameterAudit.lean"], "main-parameters.log"), "CCREL_PARAMETERS")
        config = json.loads((ROOT / "verification/main-theorem.json").read_text())
        if parameter_audit != [{"name": config["sphere_name"], "parameters": config["sphere_binders"]}, {"name": config["name"], "parameters": config["binders"]}]:
            raise RuntimeError("main parameter configuration mismatch")
        summary["checks"]["main_explicit_parameters"] = parameter_audit
        main_type = next(r["type"] for r in types if r["name"] == config["name"])
        print(config["name"] + " :\n" + main_type, flush=True)
        print("Main parameters: " + ", ".join(config["binders"]), flush=True)

        raw = run_lake(["env", "lean", "Topo/ReleaseAudit.lean"], "axioms.log")
        matches = list(re.finditer(
            r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", raw
        ))
        if [m[1] for m in matches] != names:
            raise RuntimeError("incomplete public axiom audit")
        observed = set()
        for m in matches:
            used = {s.strip() for s in (m[2] or "").split(",") if s.strip()}
            if used - ALLOWED_AXIOMS:
                raise RuntimeError(f"unapproved axioms for {m[1]}: {sorted(used - ALLOWED_AXIOMS)}")
            observed |= used
        summary["checks"]["public_axioms"] = {"declarations": len(matches), "observed": sorted(observed)}

        all_output = run_lake(["env", "lean", "verification/CheckAllDeclarations.lean"], "all-declarations.log")
        all_declarations = json_records(all_output, "CCREL_ALL_DECL")
        counts = re.findall(r"^CCREL_ALL_COUNT (\d+)$", all_output, re.M)
        if len(counts) != 1 or int(counts[0]) != len(all_declarations) or not all_declarations:
            raise RuntimeError("incomplete full project declaration audit")
        all_names = [r["name"] for r in all_declarations]
        if len(set(all_names)) != len(all_names):
            raise RuntimeError("duplicate full-audit declaration")
        for row in all_declarations:
            if row["kind"] in {"axiom", "opaque"} or row["unsafe"] or row["implemented_by"] or row["extern"]:
                raise RuntimeError("forbidden declaration metadata: " + row["name"])
            if set(row["axioms"]) - ALLOWED_AXIOMS:
                raise RuntimeError("unapproved full-audit axiom dependency: " + row["name"])
        (RESULTS / "all-declarations.json").write_text(json.dumps(all_declarations, indent=2, ensure_ascii=False) + "\n")
        summary["checks"]["all_project_axioms"] = {"declarations": len(all_declarations),
            "internal_declarations": sum(r["internal"] for r in all_declarations),
            "observed": sorted({ax for r in all_declarations for ax in r["axioms"]}),
            "no_axiom_opaque_unsafe_or_implementation_attributes": "PASS", "includes_private_and_generated": True}
        replay_output = run_lake(["env", "lean", "verification/KernelReplay.lean"], "kernel-replay.log")
        replay = json_records(replay_output, "CCREL_KERNEL_REPLAY")
        if len(replay) != 1 or replay[0]["status"] != "PASS" or replay[0]["declarations"] != len(all_declarations):
            raise RuntimeError("incomplete kernel replay")
        if replay[0]["trust_level"] != 0 or replay[0]["unsafe_or_partial_skipped"] != 0 or not replay[0]["project_declarations_absent_from_base"] or not replay[0]["ill_typed_fixture_rejected"]:
            raise RuntimeError("invalid fresh-kernel replay evidence")
        summary["checks"]["kernel_replay"] = replay[0]
        (RESULTS / "kernel-replay.json").write_text(json.dumps(replay[0], indent=2, ensure_ascii=False) + "\n")
        declarations = inventory()
        if {r["name"] for r in declarations} - set(all_names):
            raise RuntimeError("exported declaration missing from full axiom audit")
        summary["checks"]["declaration_ledger"] = {
            "exported_declarations": len(declarations),
            "theorems": sum(r["kind"] == "theorem" for r in declarations),
            "file": "verification/results/declarations.json",
        }
        summary["status"] = "PASS"
    except (OSError, ValueError, RuntimeError, subprocess.SubprocessError) as exc:
        summary["error"] = sanitize(str(exc))
        print("FAIL: " + summary["error"], file=sys.stderr, flush=True)
    finally:
        summary["elapsed_seconds"] = round(time.monotonic() - started, 3)
        (RESULTS / "summary.json").write_text(json.dumps(summary, indent=2, ensure_ascii=False) + "\n")
    if summary["status"] != "PASS":
        return 1
    print("PASS: build, complete source freeze, interpolation/option regressions, public types, all-project axiom audit, and fresh-kernel replay.")
    print("Results: verification/results/summary.json")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
