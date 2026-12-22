import Lean
import Kernel.Proofs.ConsoleRunDevicePC

namespace Kernel.Proofs.Direct.Console.Framed
open Lean Elab Command
set_option autoImplicit false

private def reportRoot := `Kernel.Proofs.Direct.Console
private def framedRoot := reportRoot ++ `Framed
private def guardRoot := `Kernel.Proofs.Direct.LoaderBoundary.Direction
private def resumeRoot := `Kernel.Proofs.Direct.Resume

private def recheckName (env : Environment) (n : Name) : Option Name := do
  if reportRoot.isPrefixOf n then
    let stronger := n.replacePrefix reportRoot framedRoot
    if env.contains stronger then return stronger
    let checked := n.replacePrefix reportRoot (guardRoot ++ `Checked.Console)
    if env.contains checked then return checked
  if n == `Kernel.Proofs.Direct.NicExec.GuardCert then return guardRoot ++ `Guard
  if (resumeRoot ++ `Plan).isPrefixOf n || (resumeRoot ++ `PlanCost).isPrefixOf n then
    return n.replacePrefix resumeRoot framedRoot
  none

private def recheck (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => (recheckName env n).map fun dst => mkConst dst us
    | _ => none

elab "console_schedule " id:ident : command => do
  let env ← getEnv
  let src := reportRoot ++ id.getId
  let name := framedRoot ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected report theorem {src}"
  let type := recheck env d.type
  unless type != d.type do throwError "Expected strengthened type for {src}"
  let value := recheck env d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.Console.Framed
