import Lean
import Kernel.Proofs.FsRunCreate
import Kernel.Proofs.JournalBlocks
import Kernel.Proofs.ColdGuardSlotRules

namespace Kernel.Proofs.Direct.FsRun.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.NicExec (GuardCert SafeJournal)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem Cert.bind {x : View} {Q R : View → Prop} {n m : Nat}
    (h : GuardCert n x Q) (next : ∀ y, Q y → GuardCert m y R) : GuardCert (n+m) x R :=
  h.bind next

theorem Cert.weaken {x : View} {Q R : View → Prop} {n : Nat}
    (h : GuardCert n x Q) (f : ∀ y, Q y → R y) : GuardCert n x R :=
  h.weaken f

theorem Cert.atPc {n : Nat} {x : View} {pc : Addr} {Q : View → Prop} (eq : x.pc = pc)
    (p : GuardCert n ⟨pc,x.regs,x.flags,x.ram⟩ Q) : GuardCert n x Q :=
  GuardCert.atPc eq p

open Lean Elab Command
private def srcName := `Kernel.Proofs.Direct.FsRun
private def dstName := `Kernel.Proofs.Direct.FsRun.Journal

private def strengthen (env : Environment) (e : Expr) : Expr :=
  let nil := mkLambda `q .default (mkConst ``Direct.Sample) (mkConst ``NicExec.SafeJournal.nil)
  let annotated := e.replace fun t =>
    if t.isAppOfArity ``Direct.Cert.issue 8 then some (mkApp t nil) else none
  annotated.replace fun t =>
    match t with
    | .const n us =>
      if (``Direct.Cert).isPrefixOf n then
        let localName := n.replacePrefix ``Direct.Cert (dstName ++ `Cert)
        let guarded := n.replacePrefix ``Direct.Cert ``NicExec.GuardCert
        some (.const (if env.contains localName then localName else guarded) us)
      else
        let newName := n.replacePrefix srcName dstName
        if srcName.isPrefixOf n && env.contains newName then some (.const newName us) else none
    | _ => none

elab "fs_journal " id:ident : command => do
  let env ← getEnv
  let src := srcName ++ id.getId
  let dst := dstName ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a theorem at {src}"
  let type := strengthen env d.type
  let value := strengthen env d.value
  liftCoreM (addDecl (.thmDecl { name := dst, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.FsRun.Journal
