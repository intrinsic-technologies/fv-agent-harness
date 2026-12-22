import Kernel.Proofs.FlowCertTransportEarlyHighSave

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs Lean Elab Command
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 650000

theorem Cold.asWorkspace {p : Addr} (h : Workspace.cold p) : Workspace p := h.1

theorem Local.Kernel.Proofs.Direct.NetRun.Early.Cold.asWorkspace {p : Addr}
    (h : Local.Kernel.Proofs.Direct.Workspace.cold p) : Workspace p := h.1

elab "kept_stack " id:ident : command => do
  let src := `Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.ProcRecovery.Cold ++ id.getId
  let dest := `Kernel.Proofs.Direct.NetRun.Early
  let aux := dest ++ `Cold.Stack ++ id.getId
  let some (.thmInfo d) := (← getEnv).find? src | throwError "Missing stack proof {src}"
  let value := d.value.replace fun t => do
    guard (t.isAppOfArity ``And.left 2)
    let lhs := t.getAppArgs[0]!
    guard (lhs.isAppOfArity ``Workspace 1)
    return mkApp (mkConst ``Cold.asWorkspace) lhs.appArg!
  liftCoreM <| addDecl (.thmDecl { name := aux, levelParams := d.levelParams, type := d.type, value })
  let a := mkIdent aux
  elabCommand (← `(command| early_guard_full $a:ident))
  let checked := dest ++ `Local ++ aux
  let some (.thmInfo result) := (← getEnv).find? checked | throwError "Missing checked stack proof"
  liftCoreM <| addDecl (.thmDecl {
    name := dest ++ `Local ++ src, levelParams := result.levelParams
    type := result.type, value := mkConst checked (result.levelParams.map Level.param) })
end Kernel.Proofs.Direct.NetRun.Early
