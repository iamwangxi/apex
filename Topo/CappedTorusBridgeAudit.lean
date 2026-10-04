import Topo.CappedTorusBridgeDiskAvoidance
import Lean.Util.CollectAxioms
import Topo.DependencyAudit

/-! Exhaustive kernel-dependency audit of the CappedTorusBridge gate declarations. -/
open Lean Elab Command

namespace Topo.CappedTorusBridgeAudit
/-- Constructor-complete closure shared with the final-stage audit. -/
def reachable (env : Lean.Environment) (roots : Array Lean.Name) : Lean.NameSet :=
  Topo.DependencyAudit.reachable env roots
end Topo.CappedTorusBridgeAudit

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.CappedTorusBridgeSurface, `Topo.CappedTorusBridgeEssential, `Topo.CappedTorusBridgeAnnulusDisk,
    `Topo.CappedTorusBridgeEssentialReverse, `Topo.CappedTorusBridgeRadial, `Topo.CappedTorusBridgePointHomotopy,
    `Topo.CappedTorusBridgeRetraction, `Topo.CappedTorusBridgeClasses, `Topo.CappedTorusBridgeDiskAvoidance]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    logInfo m!"CAPPED_TORUS_BRIDGE_DECL {n}"
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"CappedTorusBridge exhaustive audit: {names.size} declarations; whitelist passed."

run_cmd do
  let env ← getEnv
  let roots := #[`Topo.CappedTorusBridge.proper_iff_capped_essential,
    `Topo.CappedTorusBridge.standard_essential_pullback, `Topo.CappedTorusBridge.closedTorusPointKernel,
    `Topo.CappedTorusBridge.Radial.puncturedRetract_continuous,
    `Topo.CappedTorusBridge.closed_isotopy_freeHomotopic, `Topo.CappedTorusBridge.standard_classOf_eq_iff,
    `Topo.CappedTorusBridge.closed_isotopy_avoids_whole_disk]
  let forbidden := #[`Topo.GenusTwoInputs.TorusSlopes,
    `Topo.GenusTwoInputs.TorusSlopeClassification,
    `Topo.GenusTwoInputs.IncompressibleIsotopy,
    `Topo.GenusTwoInputs.SubsurfaceIntersection]
  for root in roots do
    let visited := Topo.CappedTorusBridgeAudit.reachable env #[root]
    Topo.DependencyAudit.rejectForbidden visited forbidden
      s!"Forbidden curve input dependency {root}"
    logInfo m!"CappedTorusBridge independence audit: {root}; {visited.size} constants; passed."

set_option pp.proofs false

#print Topo.CappedTorusBridge.proper_iff_capped_essential
#print Topo.CappedTorusBridge.standard_essential_pullback
#print Topo.CappedTorusBridge.ClosedTorusPointKernel
#print Topo.CappedTorusBridge.closedTorusPointKernel
#print Topo.CappedTorusBridge.closed_isotopy_freeHomotopic
#print Topo.CappedTorusBridge.standard_classOf_eq_iff
#print Topo.CappedTorusBridge.closed_isotopy_avoids_whole_disk
