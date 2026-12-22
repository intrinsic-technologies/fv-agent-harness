import Kernel.Proofs.ScheduleRunLogVisit
import Kernel.Proofs.NetRunPickFollow
import Kernel.Proofs.NetRunFirstLaunch
import Kernel.Proofs.AssemblySliceVisit
import Kernel.Proofs.FsRecoverySliceHorizon

namespace Kernel.Proofs.Direct.NetRun.Pick
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem above {a : Addr} {n : Nat} {v : BitVec n}
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1240000) :
    Avoids kept (Write.store a v).journal := by
  have old := Registry.PC.Journal.above (v := v) lo hi
  refine .store old.1 ?_ (by omega)
  rintro p hw (record | counter)
  · have := SlotModel.Schedule.Journal.bounds record
    unfold Window at hw
    omega
  · unfold BudgetBytes Window at counter
    unfold Window at hw
    omega

theorem mode (i : Fin 16) (v : BitVec 32) :
    Avoids kept (Write.store (SlotModel.Schedule.modeAddr i) v).journal := by
  have lo := SlotModel.Schedule.mode_nat i
  refine .store (Registry.PC.Journal.mode i v).1 ?_ (by omega)
  rintro p hp ((⟨j,h⟩ | ⟨j,h⟩ | h) | budget)
  · unfold Window at hp h
    by_cases eq : i.val = j.val <;> omega
  · unfold Window at hp h
    by_cases eq : i.val = j.val <;> omega
  · unfold Window at hp
    omega
  · unfold BudgetBytes Window at budget
    unfold Window at hp
    omega

theorem empty (_ : Sample) : Avoids kept [] := .nil

theorem Proof.silent {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (silent : ∀ s, Avoids kept (op.eval x s).write.journal)
    (site : Pid.Checked pc op) (ip : x.pc = pc) (ok : op.guard x)
    (next : ∀ s, Proof n ((op.eval x s).apply x) Q) : Proof (n+1) x Q :=
  .issue site ip ok silent next

theorem Proof.done {x : View} {Q : View → Prop} (h : Q x) : Proof 0 x Q :=
  AvoidCert.done h

section
variable {x : View} {Q R : View → Prop} {n m : Nat}

theorem Proof.bind (h : Proof n x Q) (next : ∀ y, Q y → Proof m y R) :
    Proof (n+m) x R := AvoidCert.bind h next

theorem Proof.weaken (h : Proof n x Q) (f : ∀ y, Q y → R y) : Proof n x R :=
  AvoidCert.weaken h f

end

open Lean Elab Command
private def journalSrc := `Kernel.Proofs.Registry.PC.Journal
private def pickDst := `Kernel.Proofs.Direct.NetRun.Pick
private def scheduleSrc := journalSrc ++ `Checked.SlotModel.Schedule

private def pickName (n : Name) : Name :=
  if scheduleSrc.isPrefixOf n then n.replacePrefix scheduleSrc pickDst
  else if (journalSrc ++ `Cert).isPrefixOf n then
    n.replacePrefix (journalSrc ++ `Cert) (pickDst ++ `Proof)
  else n.replacePrefix journalSrc pickDst

private def pickExpr (env : Environment) (e : Expr) : Expr :=
  let check := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  e.replace fun x =>
    if x.isAppOfArity ``Registry.PC.Mx.mark 5 then
      some (mkApp (mkAppN (mkConst ``Pid.stamp) x.getAppArgs) check)
    else if x.isAppOfArity ``Registry.PC.Site 1 && x.appArg!.isConstOf ``Registry.PC.Mx.Fixed then
      some (mkConst ``Pid.Checked)
    else match x with
      | .const n us =>
        if journalSrc.isPrefixOf n && env.contains (pickName n) then
          some (mkConst (pickName n) us)
        else none
      | _ => none

private partial def recheckPick (name : Name) : CoreM Unit := do
  let env ← getEnv
  unless journalSrc.isPrefixOf name && !env.contains (pickName name) do return
  let some (.thmInfo d) := env.find? name | return
  for dep in d.value.getUsedConstants do
    if dep == (journalSrc ++ `stackWord) || (journalSrc ++ `Checked).isPrefixOf dep || (journalSrc ++ `Local).isPrefixOf dep then
      recheckPick dep
  let env ← getEnv
  let type := pickExpr env d.type
  let value := pickExpr env d.value
  try
    addDecl (.thmDecl { name := pickName name, type, value, levelParams := d.levelParams })
  catch ex =>
    throwError "Checking the transport journal at {name} failed\n{ex.toMessageData}"

elab "nicbar_net_cert " id:ident : command => do
  let name := scheduleSrc ++ id.getId
  liftCoreM (recheckPick name)
  unless (← getEnv).contains (pickName name) do
    throwError "Missing checked scheduler block at {name}"

end Kernel.Proofs.Direct.NetRun.Pick
