import Lean
import Kernel.Proofs.Masked

namespace Kernel.Proofs.Direct.IRQ
open Lean Elab Command

private def generatedName (n : Name) : Name :=
  `Kernel.Proofs.Direct.IRQ.Library ++ n

private def structs : List (Name × Name) :=
  [(`Prelude.ExecutionReady, `Kernel.Proofs.Direct.IRQ.Quiet),
   (`X86Proofs.ReadyToStepCore, `Kernel.Proofs.Direct.IRQ.ArmedCore),
   (`X86Proofs.ReadyToStep, `Kernel.Proofs.Direct.IRQ.Armed)]

private def replaced (n : Name) : Option Name :=
  structs.lookup n

private def mapName (env : Environment) (n : Name) : Name := Id.run do
  if n == `X86Proofs.handleAsynchronousEvent_run then return `Kernel.Proofs.Direct.IRQ.handle
  if let some r := replaced n then return r
  if let .str base fld := n then
    if let some r := replaced base then
      let f := Name.str r fld
      if env.contains f then return f
  if env.contains (generatedName n) then return generatedName n
  return n

private def liftExpr (env : Environment) (e : Expr) : Expr :=
  e.replace fun x =>
    match x with
    | .const n us =>
      let r := mapName env n
      if r == n then none else some (.const r us)
    | .proj n i s =>
      match replaced n with
      | some r => some (.proj r i (liftProjs s))
      | none => none
    | _ => none
where
  liftProjs (e : Expr) := e.replace fun x => match x with
    | .const n us => some (.const (mapName env n) us)
    | _ => none

private partial def recheck (name : Name) : CoreM Unit := do
  let env ← getEnv
  if mapName env name != name then return
  let some (.thmInfo d) := env.find? name | return
  if !d.type.getUsedConstants.any (fun c => (replaced c).isSome) then return
  for dep in d.value.getUsedConstants do
    if let some (.thmInfo a) := env.find? dep then
      if a.type.getUsedConstants.any (fun c => (replaced c).isSome) then
        recheck dep
  let env ← getEnv
  let type := liftExpr env d.type
  let value := liftExpr env d.value
  try
    addDecl (.thmDecl { name := generatedName name, type, value, levelParams := d.levelParams })
  catch ex =>
    throwError "While checking the generalized rule for {name}\n{ex.toMessageData}"

elab "irq_rule " id:ident : command => do
  let n := id.getId
  liftCoreM (recheck n)
  unless (← getEnv).contains (generatedName n) do
    throwError "Expected a theorem about machine readiness at {n}"

end Kernel.Proofs.Direct.IRQ
