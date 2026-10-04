import Topo.CappedTorusBridgeAssembly
import Topo.CappedTorusBridgeSingle
import Topo.CappedTorusBridgeRepresent
import Lean.Util.CollectAxioms
import Topo.DependencyAudit

/-! Exhaustive kernel-dependency audit of the second CappedTorusBridge stage (R1--R3), and the full type
and parameter count of the assembly theorem replacing `curveS`. -/
open Lean Elab Command Meta

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.CappedTorusBridgeMotions, `Topo.CappedTorusBridgeExpand, `Topo.CappedTorusBridgePushOff, `Topo.CappedTorusBridgeTransverse,
    `Topo.CappedTorusBridgeIntersection, `Topo.CappedTorusBridgeAssembly, `Topo.CappedTorusBridgeSingle,
    `Topo.CappedTorusBridgeRepresent]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"CAPPED_TORUS_BRIDGE_FINAL_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"CappedTorusBridge stage-2 exhaustive audit: {names.size} declarations; whitelist passed."

/-- constants of an expression -/
def constsOf (e : Expr) : NameSet :=
  e.foldConsts {} fun c acc ↦ acc.insert c

/-- Constructor-complete closure shared with the gate audit. -/
def reachable (env : Environment) (roots : Array Name) : NameSet :=
  Topo.DependencyAudit.reachable env roots

run_cmd do
  let env ← getEnv
  let forbidden := #[`Topo.GenusTwoInputs.TorusSlopes,
    `Topo.GenusTwoInputs.TorusSlopeClassification,
    `Topo.GenusTwoInputs.IncompressibleIsotopy,
    `Topo.GenusTwoInputs.SubsurfaceIntersection]
  for premise in #[`Topo.CappedTorusBridge.ClosedTorusCurveBaer,
      `Topo.CappedTorusBridge.ClosedTorusSlopes, `Topo.CappedTorusBridge.ClosedTorusSlopesH] do
    let vis := reachable env #[premise]
    Topo.DependencyAudit.rejectForbidden vis forbidden
      s!"Forbidden closed-torus premise dependency {premise}"
    logInfo m!"CappedTorusBridge premise independence audit: {premise}; constructor fields passed."
  -- bridge theorems: no S-like constant anywhere in the transitive closure
  let roots := #[`Topo.CappedTorusBridge.intersection_closed_eq, `Topo.CappedTorusBridge.exists_motion_avoiding_disk,
    `Topo.CappedTorusBridge.transverse_of_image, `Topo.CappedTorusBridge.Expand.expandMotion_radius,
    `Topo.CappedTorusBridge.toClosed_injective, `Topo.CappedTorusBridge.toClosed_surjective, `Topo.CappedTorusBridge.closedEquiv,
    `Topo.CappedTorusBridge.intersection_toClosed]
  for root in roots do
    let vis := reachable env #[root]
    Topo.DependencyAudit.rejectForbidden vis forbidden
      s!"Forbidden curve input dependency {root}"
    logInfo m!"CappedTorusBridge stage-2 independence audit: {root}; {vis.toList.length} constants; passed."
  -- the assembly: binder (hypothesis) types contain no S-like constant, and the value
  -- avoids the S-equivalent classification statements (TorusSlopes itself is the OUTPUT type)
  for root in #[`Topo.CappedTorusBridge.torusSlopes_of_closedTorus,
      `Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus,
      `Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus_single] do
    let ci ← getConstInfo root
    let binderConsts := Topo.DependencyAudit.parameterDependencies env ci.type
    let mut ty := ci.type
    let mut count : Nat := 0
    while ty.isForall do
      ty := ty.bindingBody!
      count := count + 1
    Topo.DependencyAudit.rejectForbidden binderConsts forbidden
      s!"Hypothesis mentions forbidden statement {root}"
    logInfo m!"CappedTorusBridge assembly audit: {root}: {count} parameters; no S-like hypothesis."
  for f in #[`Topo.GenusTwoInputs.TorusSlopeClassification,
      `Topo.GenusTwoInputs.IncompressibleIsotopy, `Topo.GenusTwoInputs.SubsurfaceIntersection] do
    let vis := reachable env #[`Topo.CappedTorusBridge.torusSlopes_of_closedTorus]
    if vis.contains f then
      throwError "torusSlopes_of_closedTorus depends on {f}"
  logInfo m!"CappedTorusBridge assembly audit: torusSlopes_of_closedTorus avoids TorusSlopeClassification, L, N."

set_option pp.proofs false
#check @Topo.CappedTorusBridge.ClosedTorusClassification
#print Topo.CappedTorusBridge.ClosedTorusClassification
#print Topo.CappedTorusBridge.ClosedTorusSlopes
#check @Topo.CappedTorusBridge.torusSlopes_of_closedTorus
#check @Topo.CappedTorusBridge.torusSlopes_nonempty_of_closedTorus
#check @Topo.CappedTorusBridge.intersection_closed_eq
#check @Topo.CappedTorusBridge.exists_representative_avoiding_disk
#print axioms Topo.CappedTorusBridge.exists_representative_avoiding_disk
#check @Topo.CappedTorusBridge.closedEquiv
#check @Topo.CappedTorusBridge.exists_motion_avoiding_disk
#check @Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus
#print axioms Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus
#check @Topo.CappedTorusBridge.closedTorusCurveBaer_of_H
#print axioms Topo.CappedTorusBridge.closedTorusCurveBaer_of_H
#print axioms Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus_single
#print axioms Topo.CappedTorusBridge.torusSlopes_of_closedTorus
