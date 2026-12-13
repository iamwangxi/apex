import Lean

/-! Dependency closure includes constructor fields and mutual inductive types. -/
namespace Topo.DependencyAudit
open Lean

/-- Constants occurring anywhere in an expression, including binder domains. -/
def constsOf (e : Expr) : NameSet :=
  e.foldConsts {} fun c acc ↦ acc.insert c

/-- Follow types, values, all mutual inductive members and all constructor types.
A constructor root also visits its parent, so sibling constructors are covered. -/
def reachable (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let env := env.setExporting false
  let mut visited : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless visited.contains n do
      visited := visited.insert n
      if let some ci := env.find? n then
        for e in #[ci.type] ++ (ci.value? (allowOpaque := true)).toArray do
          todo := e.foldConsts (init := todo) fun c acc ↦
            if visited.contains c then acc else acc.push c
        match ci with
        | .inductInfo info =>
          todo := todo ++ info.all.toArray ++ info.ctors.toArray
        | .ctorInfo info => todo := todo.push info.induct
        | _ => pure ()
  return visited

/-- Expand every parameter domain through the same complete dependency closure.
The result type is deliberately excluded: deriving S may return S. -/
def parameterDependencies (env : Environment) (type : Expr) : NameSet := Id.run do
  let mut roots : Array Name := #[]
  let mut ty := type
  while ty.isForall do
    roots := ty.bindingDomain!.foldConsts roots fun c acc ↦ acc.push c
    ty := ty.bindingBody!
  return reachable env roots

/-- The same rejection step is used by both audits and memory regressions. -/
def rejectForbidden (dependencies : NameSet) (forbidden : Array Name)
    (context : String) : Elab.Command.CommandElabM Unit := do
  for name in forbidden do
    if dependencies.contains name then
      throwError "{context}: {name}"

end Topo.DependencyAudit
