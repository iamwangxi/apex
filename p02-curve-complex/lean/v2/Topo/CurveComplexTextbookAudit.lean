import Topo.CurveComplexTextbook
import Lean.Util.CollectAxioms

/-! CurveComplexTextbook kernel audit: complete types, exact binder replacement, positional
forwarding of every retained argument, reuse of `c2a`, and dependency checks. -/

open Lean Elab Command Meta

run_cmd do
  let env ← getEnv
  let expected := #[`Topo.CurveComplexTextbook.genus_two_contractible_of_closed_torus_and_surgery,
    `Topo.CurveComplexTextbook.real_strongDeformationRetraction_X_standard_of_surgery]
  let modules := #[`Topo.CurveComplexTextbookAssembly, `Topo.CurveComplexTextbook]
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if modules.contains env.header.moduleNames[idx]! then
        if ci.isUnsafe then
          throwError "Forbidden declaration: {n}"
        names := names.push n
  let generated := `Topo.CurveComplexTextbook.real_strongDeformationRetraction_X_standard_of_surgery._proof_1
  unless names.size == expected.size + 1 && expected.all names.contains &&
      names.contains generated do
    throwError "Unexpected CurveComplexTextbook declarations: {names}"
  names := names.qsort Name.quickLt
  for n in names do
    let deps ← collectAxioms n
    for dep in deps do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "Unexpected dependency {n}: {dep}"
    logInfo m!"CurveComplexTextbook dependency whitelist passed: {n}"
  logInfo m!"CurveComplexTextbook exhaustive declaration audit: {names.size} declarations; passed."

run_cmd do
  let binders (e : Expr) : Array (Name × BinderInfo × Expr) := Id.run do
    let mut ty := e
    let mut out := #[]
    while ty.isForall do
      out := out.push (ty.bindingName!, ty.bindingInfo!, ty.bindingDomain!)
      ty := ty.bindingBody!
    return out
  let checkPair (oldName newName : Name) (oldCount newCount : Nat) : MetaM Unit := do
    let oldInfo ← getConstInfo oldName
    let newInfo ← getConstInfo newName
    let old := binders oldInfo.type
    let fresh := binders newInfo.type
    unless old.size == oldCount && fresh.size == newCount do
      throwError "Incorrect counts: {oldName}: {old.size}; {newName}: {fresh.size}"
    unless old[13]!.1 == `c5s &&
        old[13]!.2.2 == mkConst `Topo.ClassicalInputs.BigonSurgeryWithSpectators do
      throwError "The original C5s position or type changed: {oldName}"
    unless fresh[13]!.1 == `properArc &&
        fresh[13]!.2.1 == BinderInfo.default &&
        fresh[13]!.2.2 == mkConst `Topo.PLBigonSurgery.ProperDiskArcSchoenflies &&
        fresh[14]!.1 == `alexander &&
        fresh[14]!.2.1 == BinderInfo.default &&
        fresh[14]!.2.2 == mkConst `Topo.PLBigonSurgery.DiskAlexander do
      throwError "Incorrect disk-input replacement: {newName}"
    for j in [0:fresh.size] do
      let (n, bi, dom) := fresh[j]!
      let source := if j == 13 || j == 14 then "new disk input" else "retained input"
      if j != 13 && j != 14 then
        let k := if j < 13 then j else j - 1
        unless n == old[k]!.1 && bi == old[k]!.2.1 && dom == old[k]!.2.2 do
          throwError "Binder mismatch at new position {j + 1}: {newName}"
      unless bi == BinderInfo.default do
        throwError "Unexpected implicit binder: {newName}: {n}"
      let cs := dom.foldConsts (#[] : Array Name) fun c acc ↦ acc.push c
      for c in #[`Topo.ClassicalInputs.BigonSurgeryWithSpectators,
          `Topo.PLBigonSurgery.ClassicalSurgeryInputs, `Topo.GenusTwoInputs.TorusSlopes] do
        if cs.contains c then
          throwError "Unexpected input predicate: {newName}: {n}: {c}"
      logInfo m!"CURVE_COMPLEX_TEXTBOOK_PARAM {newName} [{j + 1}] {n} : {dom}; {source}"
    forallTelescope newInfo.type fun xs target ↦ do
      let input ← mkAppM `Topo.PLBigonSurgery.ClassicalSurgeryInputs.mk #[xs[3]!, xs[13]!, xs[14]!]
      let surgery ← mkAppM `Topo.PLBigonSurgery.bigonSurgeryWithSpectators_of_classical #[input]
      let expectedArgs := (Array.range oldCount).map fun i ↦
        if i < 13 then xs[i]! else if i == 13 then surgery else xs[i + 1]!
      let some val := newInfo.value? (allowOpaque := true)
        | throwError "Missing proof or construction: {newName}"
      let body := val.beta xs
      let mut actualArgs := body.getAppArgs
      unless body.getAppFn.isConstOf oldName && actualArgs.size == oldCount do
        throwError "Construction does not directly apply the original interface: {newName}"
      -- Lean extracts the disk-input proof from the data-valued retraction.
      -- Expand only this generated proof, then compare syntax without reduction
      -- of any classical input or any appeal to proof irrelevance.
      let aux := `Topo.CurveComplexTextbook.real_strongDeformationRetraction_X_standard_of_surgery._proof_1
      let actualSurgery := actualArgs[13]!
      if actualSurgery.getAppFn.isConstOf aux then
        unless actualSurgery.getAppArgs == #[xs[3]!, xs[13]!, xs[14]!] do
          throwError "Generated proof receives incorrect disk inputs: {newName}"
        let auxInfo ← getConstInfo aux
        let some auxValue := auxInfo.value? (allowOpaque := true)
          | throwError "Missing generated proof body"
        actualArgs := actualArgs.set! 13 (auxValue.beta actualSurgery.getAppArgs)
      unless actualArgs == expectedArgs do
        throwError "Proof does not forward the exact expected arguments: {newName}"
      -- This is syntactic: proof irrelevance cannot hide a dropped argument.
      for x in xs do
        unless body.containsFVar x.fvarId! do
          throwError "An interface parameter is absent from the construction: {x}"
      let mut oldTarget := oldInfo.type
      for arg in expectedArgs do
        unless oldTarget.isForall do
          throwError "Original type ended early: {oldName}"
        unless ← isDefEq oldTarget.bindingDomain! (← inferType arg) do
          throwError "Forwarded argument has incorrect type: {arg}"
        oldTarget := oldTarget.bindingBody!.instantiate1 arg
      unless ← isDefEq oldTarget target do
        throwError "Conclusion changed: {newName}"
      logInfo m!"CURVE_COMPLEX_TEXTBOOK_FORWARD {newName}: every retained parameter forwarded once in order; c2a reused in jordan; properArc and alexander supplied to the complete PLBigonSurgery C5s construction; conclusion preserved."
    logInfo m!"CURVE_COMPLEX_TEXTBOOK_COUNT {oldName}: {oldCount}; {newName}: {newCount}; passed."
  liftTermElabM do
    checkPair `Topo.CappedTorusBridge.genus_two_contractible_of_closed_torus
      `Topo.CurveComplexTextbook.genus_two_contractible_of_closed_torus_and_surgery 44 45
    checkPair `Topo.CurveComplexContractibility.real_strongDeformationRetraction_X_standard
      `Topo.CurveComplexTextbook.real_strongDeformationRetraction_X_standard_of_surgery 14 15

set_option pp.proofs true
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option format.width 120

#check @Topo.CurveComplexTextbook.genus_two_contractible_of_closed_torus_and_surgery
#check @Topo.CurveComplexTextbook.real_strongDeformationRetraction_X_standard_of_surgery
#print axioms Topo.CurveComplexTextbook.genus_two_contractible_of_closed_torus_and_surgery
#print axioms Topo.CurveComplexTextbook.real_strongDeformationRetraction_X_standard_of_surgery
#print axioms Topo.CurveComplexTextbook.real_strongDeformationRetraction_X_standard_of_surgery._proof_1
