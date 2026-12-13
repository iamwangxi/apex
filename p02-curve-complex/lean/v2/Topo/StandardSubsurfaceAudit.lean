import Topo.StandardSubsurfaceAssembly
import Lean.Util.CollectAxioms

/-! Exhaustive provenance and final-parameter verification for StandardSubsurfaceCurves. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.SubsurfaceStandardInputs, `Topo.SubsurfaceCurveGeometry, `Topo.SubsurfaceIntersectionProof,
    `Topo.SubsurfaceAnnulus, `Topo.SubsurfaceIsotopyProof, `Topo.StandardSubsurfaceAssembly]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        if let .axiomInfo _ := ci then
          throwError "Forbidden constant: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"SUBSURFACE_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"StandardSubsurfaceCurves exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let ci ← getConstInfo `Topo.StandardSubsurfaceCurves.genus_two_contractible_of_standard_curves
  let mut ty := ci.type
  let mut params : Array Name := #[]
  while let .forallE n _ body _ := ty do
    params := params.push n
    ty := body
  let expected := #[`c1, `c1r, `c3, `c1e, `c2a, `c2b, `c4i, `c4l, `c4m, `c4d,
    `c5e, `c5g, `c5c, `c5s, `fill, `hHcone, `hHL, `hMC, `hCC, `hBH,
    `hDCC, `hOCC, `hE, `hTC, `hHR, `hHatcher, `curveG, `curveP, `curveC,
    `curveA, `curveT, `curveI, `curveB, `curveE, `diskJ, `boundary, `interiorG,
    `interiorB, `annulusC, `disjointA, `interiorE, `parallel, `curveS]
  unless params == expected do
    throwError "Unexpected final parameters: {params}"
  logInfo m!"StandardSubsurfaceCurves final parameter audit: exactly {params.size} individually named inputs; L/N removed."
