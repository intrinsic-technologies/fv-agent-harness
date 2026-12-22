import Lean

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
open Lean Elab Command
set_option autoImplicit false
set_option maxHeartbeats 400000

private def slot := `Kernel.Proofs.Direct.SlotModel
private def caller := `Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl
private def scan := `Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline
private def here := `Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History

private def replaceName (env : Environment) (n : Name) : Name := Id.run do
  if n == slot ++ `Site then return here ++ `Read
  if (slot ++ `Cert).isPrefixOf n then return n.replacePrefix (slot ++ `Cert) (here ++ `Trail)

  if n == caller ++ `AtRet.finish then return here ++ `AtRet.finish
  if let .str parent leaf := n then
    if parent == caller || parent == scan || parent == slot ++ `WordCompare then
      let candidate := Name.str here leaf
      if env.contains candidate then return candidate
  return n

private def replay (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n us =>
      let r := replaceName env n
      if r == n then none else some (.const r us)
    | _ => none

elab "fcntl_trace " dest:ident " from " src:ident : command => do
  let env ← getEnv
  let name := slot ++ src.getId
  let some (.thmInfo d) := env.find? name | throwError "Expected a slot theorem at {name}"
  let type := replay env d.type
  let value := replay env d.value
  liftCoreM (addDecl (.thmDecl { name := here ++ dest.getId, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl.History
