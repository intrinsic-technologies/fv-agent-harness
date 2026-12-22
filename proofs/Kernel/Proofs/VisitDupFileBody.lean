import Kernel.Proofs.SysCallDup2Typed
import Kernel.Proofs.RunGuardPhysicalReleaseSweep
import Kernel.Proofs.HighCopyStackCycle
import Kernel.Proofs.NanoTimeSlotCall

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.LoaderBoundary (Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid refAddr ref_nat)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace Prologue
abbrev kept := Kernel.Proofs.Registry.PC.ReapJournal.kept
abbrev Cert := Kernel.Proofs.Registry.PC.ReapJournal.Cert

leaf_journal_in Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap.Prologue SlotModel.FsRun.Dup2.prologue

end Prologue

theorem avoidStack {s : Addr} (area : Inside Workspace s 40) (low : 0x1220000 ≤ s.toNat)
    (a : Addr) (part : s.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ s.toNat + 40) (v : Addr) :
    Avoids (Widen ReleaseAll) (Write.store a v).journal := by
  have bound := area.1
  apply widenStore (Dup2.avoidStack area low a part v) (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

theorem avoidRef {n : BitVec 16} (ok : Valid n) (v : BitVec 32) :
    Avoids (Widen ReleaseAll) (Write.store (refAddr n) v).journal := by
  have addr := ref_nat ok
  have hi := ok.2
  apply widenStore (Dup2.avoidRef ok v) (by omega)
  intro p hp hit
  have := hit.bounds
  unfold Window at hp
  omega

reap_release Kernel.Proofs.Direct.SlotModel.FsRun.Dup2 for install invoke

leaf_replay Kernel.Proofs.Direct.SlotModel.FsRun.Dup2 keeping Kernel.Proofs.Direct.SlotModel.FsRecovery.Close.ReleaseAll for
  avoidStackAt pushes pushesWithFramePointer loads loadsWithFramePointer acquireAvoid target restore emptyPath

theorem kept {U : Fin 4 → Prop} {p : Addr} (hp : Widen (ReleaseP U) p) : Prologue.kept p :=
  hp.elim (fun h => .inl (FsRecovery.Close.ReleaseP.kept h)) Or.inr

open Lean Elab Command in
run_cmd do
  let source := `Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
  let target ← getCurrNamespace
  let closeNs := `Kernel.Proofs.Direct.SlotModel.FsRecovery.Close
  let journal := `Kernel.Proofs.Registry.PC.Journal
  let miss := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  for key in [`releaseCall, `releasePathU, `sys_dup2V] do
    let env ← getEnv
    let some (.thmInfo th) := env.find? (source ++ key) | throwError "Missing dup2 proof {key}"
    let widen := fun (e : Expr) => e.replace fun t =>
      if t.isAppOfArity ``Kernel.Proofs.Registry.PC.Mx.mark 5 then
        some (mkApp (mkAppN (mkConst ``Kernel.Proofs.Registry.PC.Avoid.markOther) t.getAppArgs) miss)
      else if t.isAppOfArity ``Kernel.Proofs.Registry.PC.Site 1 &&
          t.appArg!.isConstOf ``Kernel.Proofs.Registry.PC.Mx.Fixed then
        some (mkConst ``Kernel.Proofs.Registry.PC.Avoid.OtherSite)
      else match t with
        | .const n us =>
          let dst :=
            if n == ``Kernel.Proofs.Registry.PC.Avoid.Cert then ``Kernel.Proofs.Registry.PC.Avoid.OtherCert
            else if n == closeNs ++ `ReleaseP.kept then target ++ `kept
            else if n == journal ++ `above then ``Kernel.Proofs.Registry.PC.ReapJournal.above
            else if journal.isPrefixOf n then n.replacePrefix journal (target ++ `Prologue)
            else if closeNs.isPrefixOf n then n.replacePrefix closeNs (closeNs ++ `Reap)
            else n.replacePrefix source target
          if dst != n && env.contains dst then some (.const dst us) else none
        | _ => none
    let type := widen th.type
    if type == th.type then throwError "Unchanged dup2 certificate {key}"
    liftCoreM (addDecl (.thmDecl {
      name := target ++ key
      type := type
      value := widen th.value
      levelParams := th.levelParams }))

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2.Reap
