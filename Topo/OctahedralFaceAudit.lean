import Topo.OctahedralTwelveArcFace
import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules := #[`Topo.OctahedralArcGeometry, `Topo.OctahedralTwelveArcFace]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then throwError "Forbidden declaration: {n}"
        match ci with
        | .axiomInfo _ => throwError "Unproved declaration: {n}"
        | .opaqueInfo _ => throwError "Hidden implementation: {n}"
        | _ => pure ()
        names := names.push n
  names := names.qsort Name.quickLt
  for n in names do
    elabCommand (← `(#print axioms $(mkIdent n)))
    let axs ← collectAxioms n
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected dependency {n}: {ax}"
  logInfo m!"Octahedral exhaustive audit: {names.size} declarations; whitelist passed."

#check Topo.OctahedralTwelveArcFace.exists_common_twelve_face
#check Topo.OctahedralTwelveArcFace.arcComplex_maximum_face_size
#check Topo.OctahedralTwelveArcFace.X_maximum_face_size
