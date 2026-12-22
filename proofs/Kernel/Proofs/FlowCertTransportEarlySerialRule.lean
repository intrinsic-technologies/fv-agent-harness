import Kernel.Proofs.FlowCertTransportEarlySerialDevice
import Kernel.Proofs.FlowCertTransportEarlySerialBridge

namespace Kernel.Proofs.Direct.NetRun.Early.SerialRule
open Lean Elab Command
set_option autoImplicit false

private def source := `Kernel.Proofs.Direct.Console.Framed
private def target := `Kernel.Proofs.Direct.NetRun.Early.Serial
private def guardRoot := `Kernel.Proofs.Direct.LoaderBoundary.Direction
private def early := `Kernel.Proofs.Direct.NetRun.Early

private def redirect (n : Name) : Name :=
  if source.isPrefixOf n then n.replacePrefix source target
  else if (guardRoot ++ `Guard).isPrefixOf n then
    n.replacePrefix (guardRoot ++ `Guard) (early ++ `DirGuard)
  else early ++ `Local ++ n

private def recheck (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => if env.contains (redirect n) then some (.const (redirect n) us) else none
    | _ => none

elab "early_console " id:ident : command => do
  let env ← getEnv
  let src := source ++ id.getId
  let name := target ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a framed console theorem {src}"
  let type := recheck env d.type
  unless type != d.type do throwError "Expected a stronger report type for {src}"
  let value := recheck env d.value
  liftCoreM (addDecl (.thmDecl { name, type, value, levelParams := d.levelParams }))
end Kernel.Proofs.Direct.NetRun.Early.SerialRule
