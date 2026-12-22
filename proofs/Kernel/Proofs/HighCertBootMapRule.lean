import Lean
import Kernel.Proofs.UserMapRunPagePublic
import Kernel.Proofs.UserMapRunLow
import Kernel.Proofs.JournalBlocks
import Kernel.Proofs.LoaderBoundaryDirectionReport

namespace Kernel.Proofs.Direct.HighCertBoot.Mapping
open Lean Elab Command
open X86.Machine Kernel.Spec Kernel.Spec.Platform
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxHeartbeats 300000

theorem emptyLog : ∀ _ : Sample, SafeJournal [] := fun _ => .nil

theorem atPc {n} {x : View} {pc : Addr} {Q : View → Prop} (eq : x.pc = pc)
    (p : GuardCert n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : GuardCert n x Q :=
  GuardCert.atPc eq p

theorem bind {x : View} {Q R : View → Prop} {n m : Nat}
    (h : GuardCert n x Q) (next : ∀ y, Q y → GuardCert m y R) :
    GuardCert (n+m) x R :=
  h.bind next

theorem weaken {x : View} {Q R : View → Prop} {n : Nat}
    (h : GuardCert n x Q) (f : ∀ y, Q y → R y) : GuardCert n x R :=
  h.weaken f

private def origin := `Kernel.Proofs.Direct.UserMap
private def dest := `Kernel.Proofs.Direct.HighCertBoot.Mapping
private def cert := `Kernel.Proofs.Direct.Cert
private def guarded := `Kernel.Proofs.Direct.NicExec.GuardCert

private def replaceName (env : Environment) (n : Name) (us : List Level) : Option Expr := do
  if origin.isPrefixOf n then
    let replacement := n.replacePrefix origin dest
    if env.contains replacement then return mkConst replacement us
  guard (cert.isPrefixOf n)
  let rule := n.replacePrefix cert dest
  if n != cert && env.contains rule then return mkConst rule us
  let rule := n.replacePrefix cert guarded
  guard (env.contains rule)
  return mkConst rule us

private def translated (env : Environment) (e : Expr) : Expr :=
  let changed := e.replace fun t => match t with
    | .const n us => replaceName env n us
    | _ => none
  changed.replace fun t =>
    if t.isAppOfArity ``GuardCert.issue 8 then some (mkApp t (mkConst ``emptyLog)) else none

elab "boot_map_check " id:ident : command => do
  let env ← getEnv
  let name := origin ++ id.getId
  let some (.thmInfo d) := env.find? name | throwError "Missing UserMap theorem {name}"
  unless d.type.getUsedConstants.contains cert do throwError "Expected a Cert at {name}"
  let type := translated env d.type
  let value := translated env d.value
  liftCoreM <| addDecl (.thmDecl { name := dest ++ id.getId, type, value, levelParams := d.levelParams })

end Kernel.Proofs.Direct.HighCertBoot.Mapping
