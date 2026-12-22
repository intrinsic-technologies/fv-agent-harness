import Kernel.Proofs.RunGuardPhysicalScan
import Kernel.Proofs.UserFaultCheckedSwitchProtectMx

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct.LoaderBoundary (Avoids AvoidCert)
open SlotModel.SysTransition (Caller Retry RetryBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000

def ParkDispatchBytes (p : Addr) : Prop := RetryBytes p ∨ ScanLog.kept p

theorem ParkDispatchBytes.input {p : Addr} (h : ParkDispatchBytes p) : Inputs p :=
  h.elim RetryBytes.input ScanLog.input

abbrev ParkDispatchCert := AvoidCert ParkDispatchBytes ScanLog.Mark

theorem parkDispatchStack {a v : Addr}
    (old : Avoids RetryBytes (Write.store a v).journal)
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    Avoids ParkDispatchBytes (Write.store a v).journal := by
  have kept := ScanLog.stack (v := v) lo hi
  exact ⟨old.1,fun p b mem h => h.elim (old.2 p b mem) (kept.2 p b mem)⟩

theorem parkDispatchPush {i : Fin 16} {x : View} {ret : Addr} (h : Caller i ret x) (v : Addr) :
    Avoids ParkDispatchBytes (Write.store (x.regs[4]-8) v).journal := by
  have lo := h.lo
  have hi := h.hi
  exact parkDispatchStack (SlotModel.SysTransition.RetrySafe.pushLog h v)
    (by rw [h.sp]; omega) (by rw [h.sp]; omega)

theorem parkDispatchCall {i : Fin 16} {sp : Addr} {x : View} (h : Retry i sp x) :
    Avoids ParkDispatchBytes (Write.store sp 0x20858a#64).journal :=
  parkDispatchStack h.log (by rcases h.stack with rfl | rfl <;> decide)
    (by rcases h.stack with rfl | rfl <;> decide)

section
open Lean Elab Command

private def parkJournalName (n : Name) : Name :=
  n.replacePrefix `Kernel.Proofs.Registry.PC.RetryMx
    `Kernel.Proofs.Direct.RunGuardCold.ParkDispatchLog

private def parkJournalTerm (env : Environment) (e : Expr) : Expr :=
  e.replace fun t =>
    if t.isAppOfArity ``Registry.PC.Mx.mark 5 then
      let args := t.getAppArgs
      let miss := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
      some (mkApp4 (mkConst ``ScanLog.stamp) args[0]! args[1]! t miss)
    else if t.isAppOfArity ``Registry.PC.Site 1 && t.appArg!.isConstOf ``Registry.PC.Mx.Fixed then
      some (mkConst ``ScanLog.Mark)
    else match t with
      | .const n us =>
        let out := if n == ``Registry.PC.RetryMx.Proof then ``ParkDispatchCert
          else if n == ``RetryBytes then ``ParkDispatchBytes
          else if n == ``SlotModel.SysTransition.RetrySafe.pushLog then ``parkDispatchPush
          else if n == ``SlotModel.SysTransition.Retry.log then ``parkDispatchCall
          else parkJournalName n
        if out != n && env.contains out then some (.const out us) else none
      | _ => none

private partial def parkJournalCheck (src : Name) : CoreM Unit := do
  if src == ``Registry.PC.RetryMx.Proof || !(`Kernel.Proofs.Registry.PC.RetryMx).isPrefixOf src then
    return
  let dst := parkJournalName src
  let env ← getEnv
  if env.contains dst then return
  let some info := env.find? src | throwError "Missing dispatcher declaration {src}"
  let body ← match info with
    | .thmInfo th => pure th.value
    | .defnInfo d => pure d.value
    | _ => throwError "Unexpected dispatcher declaration {src}"
  for dep in info.type.getUsedConstants ++ body.getUsedConstants do
    parkJournalCheck dep
  let env ← getEnv
  let type := parkJournalTerm env info.type
  let value := parkJournalTerm env body
  try
    match info with
    | .thmInfo th =>
      addDecl (.thmDecl { name := dst, type, value, levelParams := th.levelParams })
    | .defnInfo d =>
      addDecl (.defnDecl { d with name := dst, type, value, all := [dst] })
    | _ => throwError "Unexpected dispatcher declaration {src}"
  catch ex =>
    throwError "Checking {src} with scheduler stores failed\n{ex.toMessageData}"

run_cmd do
  liftCoreM (parkJournalCheck ``Registry.PC.RetryMx.Checked.SlotModel.SysTransition.Retry.guarded)
  liftCoreM (parkJournalCheck ``Registry.PC.RetryMx.Checked.SlotModel.SysTransition.RetrySafe.ordinary)
end

theorem parkGuardedCert {i : Fin 16} {sp : Addr} {x : View} (h : Retry i sp x) :
    ParkDispatchCert 2 x (SlotModel.SysTransition.RetryCaller i sp x) :=
  ParkDispatchLog.Checked.SlotModel.SysTransition.Retry.guarded h

theorem parkOrdinaryCert {i : Fin 16} {ret : Addr} {x : View} (call : Caller i ret x)
    (small : (SlotModel.SysTransition.number x).toNat < 34) :
    ∃ m, ParkDispatchCert m x
      (SlotModel.SysTransition.Handler x (SlotModel.SysTransition.number x).toNat ret) :=
  ParkDispatchLog.Checked.SlotModel.SysTransition.RetrySafe.ordinary call small

end Kernel.Proofs.Direct.RunGuardCold
