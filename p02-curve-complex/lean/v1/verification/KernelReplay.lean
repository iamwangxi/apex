import Topo
import Lean.Replay

/-! Recheck every project constant in a fresh kernel environment at trust level zero. -/
open Lean Elab Command in
run_cmd do
  let source := (← getEnv).setExporting false
  let isProject := fun (name : Name) =>
    let s := name.toString
    s == "Statements" || s == "Topo" || s.startsWith "Topo."
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut partialHelpers : Array String := #[]
  for (name, info) in source.toKernelEnv.constants.toList do
    if let some idx := source.getModuleIdxFor? name then
      if isProject source.header.moduleNames[idx.toNat]! then
        if info.isUnsafe then
          throwError "Unsafe project constant cannot be replayed: {name}"
        if info.isPartial then
          let .str totalName "_unsafe_rec" := name |
            throwError "Unsupported partial project constant: {name}"
          let some total := source.find? totalName |
            throwError "Missing total counterpart for compiler helper: {name}"
          unless !total.isPartial && !total.isUnsafe && total.type == info.type do
            throwError "Invalid total counterpart for compiler helper: {name}"
          let some totalValue := total.value? (allowOpaque := true) |
            throwError "Missing total-counterpart body: {totalName}"
          if totalValue.getUsedConstants.contains name then
            throwError "Total counterpart depends on partial helper: {totalName}"
          let .defnInfo helper := info | throwError "Unexpected partial helper kind: {name}"
          let value := helper.value.replace fun e =>
            match e with
            | .const n levels => if n == name then some (.const totalName levels) else none
            | _ => none
          constants := constants.insert name (.defnInfo { helper with safety := .safe, value })
          partialHelpers := partialHelpers.push name.toString
        else
          constants := constants.insert name info
  let raw ← liftIO <| IO.FS.readFile "verification/results/all-declarations.json"
  let .ok entries := (Json.parse raw).bind Json.getArr? |
    throwError "Missing full declaration audit for kernel replay"
  let mut expected : Std.HashSet String := {}
  for entry in entries do
    let .ok name := entry.getObjValAs? String "name" |
      throwError "Malformed full declaration audit entry"
    expected := expected.insert name
  unless expected.size == constants.size do
    throwError "Replay declaration count differs from full audit"
  for (name, _) in constants.toList do
    unless expected.contains name.toString do
      throwError "Kernel replay declaration missing from full audit: {name}"
  let imports : Array Import := (source.header.moduleNames.filter fun n => !isProject n).map
    fun name => { module := name }
  let base ← liftIO <| importModules imports {} (trustLevel := 0)
  unless base.header.trustLevel == 0 do
    throwError "Fresh kernel environment must have trust level zero"
  for (name, _) in constants.toList do
    if (base.find? name).isSome then
      throwError "Project declaration already present in fresh base: {name}"
  let checked ← liftIO <| Kernel.Environment.replay constants base.toKernelEnv
  for (name, _) in constants.toList do
    unless (checked.find? name).isSome do
      throwError "Project declaration missing after kernel replay: {name}"
  -- This ill-typed constant is data only, never added to the source environment.
  let badName := `VerifierIllTypedReplayFixture
  let bad : ConstantInfo := .thmInfo {
    name := badName, levelParams := [], type := .const `True [],
    value := .lit (.natVal 0) }
  let mut fixture : Std.HashMap Name ConstantInfo := {}
  fixture := fixture.insert badName bad
  let rejected ← liftIO do
    try
      let _ ← Kernel.Environment.replay fixture base.toKernelEnv
      pure false
    catch ex =>
      unless ex.toString.contains "type mismatch" do
        throw <| IO.userError s!"Unexpected replay-fixture error: {ex}"
      pure true
  unless rejected do
    throwError "Kernel replay accepted an ill-typed constant"
  let record := Json.mkObj [
    ("status", toJson "PASS"), ("declarations", toJson constants.size),
    ("dependency_modules", toJson imports.size), ("trust_level", toJson (0 : Nat)),
    ("project_declarations_absent_from_base", toJson true),
    ("audit_declaration_set_matched", toJson true),
    ("unsafe_or_partial_skipped", toJson (0 : Nat)),
    ("partial_compiler_helpers_body_checked", toJson partialHelpers.toList),
    ("constructors_and_recursors_validated", toJson true),
    ("ill_typed_fixture_rejected", toJson rejected)]
  logInfo s!"CCREL_KERNEL_REPLAY {record.compress}"
