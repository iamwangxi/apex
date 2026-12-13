import Topo.SurgerySpecifications
import Topo.ArcSurgerySideSplit
import Topo.CappedTorusBridgeAudit
import Topo.CappedTorusBridgeFinalAudit

/-! Memory fixtures are kernel-checked in an immutable environment copy only.
No fixture is inserted into the imported project environment or compiled library. -/
open Lean Elab Command

run_cmd do
  let source := (← getEnv).setExporting false
  let mode := (← liftIO <| IO.getEnv "CCREL_DEPENDENCY_CASE").getD "benign-gate"
  let hidden := `VerifierMemoryHidden
  let outer := `VerifierMemoryOuter
  let choice := `VerifierMemoryChoice
  let premise := `VerifierMemoryHiddenPremise
  let nestedPremise := `VerifierMemoryNestedPremise
  let parameter := `VerifierMemoryParameter
  let target := if mode.startsWith "derived-alexander" then `Topo.PLBigonSurgery.DiskAlexander
    else if mode.startsWith "derived-lifting" then `Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting
    else if mode.startsWith "derived-annulus" then `Topo.GenusTwoInputs.AnnulusIsotopy
    else if mode.startsWith "derived-schoenflies" then `Topo.StandardSubsurfaceCurves.DiskSchoenflies
    else if mode.startsWith "derived-boundary" then `Topo.StandardSubsurfaceCurves.BoundaryPreservation
    else if mode.startsWith "side-subspec" then
      `Topo.MarkedSphere.ArcSurgerySideSplit.WholeIntervalMatching
    else if mode.startsWith "work" || mode == "benign-local" then `Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide
    else `Topo.GenusTwoInputs.TorusSlopes
  let forbidden := #[target]
  let field := if mode.startsWith "benign" then mkConst `Nat
    else mkConst target
  let type := mkSort (.succ .zero)
  let makeType := fun (name : Name) (domain : Expr) =>
    Declaration.inductDecl [] 0 [{
      name := name
      type := type
      ctors := [{
        name := Name.str name "mk"
        type := mkForall `field .default domain (mkConst name)
      }]
    }] false
  let addChecked := fun (env : Environment) (decl : Declaration) => do
    match env.addDeclCore 0 0 decl none with
    | .ok next => pure next
    | .error error => throwKernelException error
  let env ← addChecked source (makeType hidden field)
  let env ← addChecked env (makeType outer (mkConst hidden))
  let env ← addChecked env (Declaration.inductDecl [] 0 [{
    name := choice
    type := type
    ctors := [{
      name := Name.str choice "clear"
      type := mkConst choice
    }, {
      name := Name.str choice "hidden"
      type := mkForall `field .default (mkConst outer) (mkConst choice)
    }]
  }] false)
  let makePremise := fun (name parent : Name) => Declaration.defnDecl {
    name := name
    levelParams := []
    type := mkSort .zero
    value := mkApp (mkConst `Nonempty [.succ .zero]) (mkConst parent)
    hints := .abbrev
    safety := .safe
  }
  let env ← addChecked env (makePremise premise hidden)
  let env ← addChecked env (makePremise nestedPremise outer)
  let env ← addChecked env (Declaration.thmDecl {
    name := parameter
    levelParams := []
    type := mkForall `hypothesis .default (mkConst nestedPremise) (mkConst `True)
    value := mkLambda `hypothesis .default (mkConst nestedPremise) (mkConst `True.intro)
  })
  unless (source.find? hidden).isNone && (source.find? premise).isNone do
    throwError "Memory fixture leaked into the source environment"
  let dependencies ← if mode.endsWith "local" then
    pure <| Topo.DependencyAudit.reachable env #[premise]
   else if mode.endsWith "nested" then
    pure <| Topo.DependencyAudit.reachable env #[nestedPremise]
   else if mode.endsWith "parameter" && (mode.startsWith "work" || mode.startsWith "derived") then
    let some info := env.find? parameter | throwError "Missing work parameter fixture"
    pure <| Topo.DependencyAudit.parameterDependencies env info.type
   else match mode with
    | "structure-gate" | "benign-gate" =>
      pure <| Topo.CappedTorusBridgeAudit.reachable env #[premise]
    | "structure-final" => pure <| reachable env #[premise]
    | "nested-structure-final" => pure <| reachable env #[nestedPremise]
    | "inductive-sibling-gate" =>
      pure <| Topo.CappedTorusBridgeAudit.reachable env #[choice.str "clear"]
    | "parameter-final" | "benign-parameter" =>
      let some info := env.find? parameter | throwError "Missing memory parameter fixture"
      pure <| Topo.DependencyAudit.parameterDependencies env info.type
    | _ => throwError "Unknown dependency regression case"
  Topo.DependencyAudit.rejectForbidden dependencies forbidden "DEPENDENCY_FIXTURE FAIL"
  if mode.startsWith "benign" then
    logInfo "DEPENDENCY_FIXTURE CONTROL PASS; source environment unchanged"
  else
    logInfo "DEPENDENCY_FIXTURE ACCEPTED; forbidden dependency was missed"
