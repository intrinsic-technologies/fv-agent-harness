import Kernel.Proofs.ProcessSwitchInstall
import Kernel.Proofs.ProcessSwitchLanding
import Kernel.Proofs.ProcessSwitchRescan
import Kernel.Proofs.ProcessSwitchFiles

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (roundSlot stateWord)
open SlotModel.SysTransition (procWord)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 540000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y : PlatformState} {u : Option (Fin 16)} {ret ip result sp : Addr}
  {j k l m n first q t r : Nat} {idle flag : Bool} {i v : Fin 16}

theorem installByUser (p : ParkFacts w e sig b u ret false k x)
    (kernel : SlotModel.KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice v ret (view x)) (run : stateWord x.cpu.external v = 1)
    (le : k ≤ l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ o d c, k < d ∧ d < l ∧
      Span e sig (ParkInstallTick e sig (Schedule.ChangeDetail w e sig o)) k x d c ∧
      Installed w e sig b x v o ret d c := by
  obtain ⟨o,cost,pos,plan⟩ := install p kernel allowed pick run
  obtain ⟨d,c,lo,hi,path,_,out⟩ := beforeUser plan (fun tick => tick.1.1.1.check.priv.2)
    p.actual p.covered p.ready.core.priv le user
  exact ⟨o,d,c,by omega,hi,path,out⟩

theorem Waiting.select (s : Waiting w e sig b j i ip result 1 q x)
    (p : ParkFacts w e sig b u ret false k x)
    (kernel : SlotModel.KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice i ret (view x)) (lo : j ≤ k) (hi : k ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (next : ProcessView.Next (Kernel.Spec.Execution.traceWith e sig b) i j l) :
    ∃ c, Returned w e sig b j i ip result l c ∧ Frames i x c ∧
      Frame (UserState.Reads i) (traceWith e sig b q).cpu.external c.cpu.external ∧ FetchClear c := by
  have user := (ProcessBoundary.visit p.boot cov next.stop).2.user.cpu.ready.slot.user.cpl
  obtain ⟨o,d,z,low,high,path,out⟩ :=
    installByUser p kernel allowed pick s.saved.state hi user
  obtain ⟨c,returned,fr,read,_,clear⟩ :=
    (s.installed out path).land out.landing (by omega) (by omega) cov next
  have installed : Frames i x z :=
    ⟨fun _ _ => out.frame.mono fun _ hp => SlotModel.Schedule.ChangeBytes.held o hp,
      out.reads path⟩
  exact ⟨c,returned,installed.trans fr,read,clear⟩

theorem WaitingFresh.select (s : WaitingFresh i ip sp a x)
    (p : ParkFacts w e sig b u ret false k x)
    (kernel : SlotModel.KernelState x) (allowed : ret = 0x2070b2 ∨ ret = 0x2071d0)
    (pick : ParkChoice i ret (view x)) (lo : ip.toNat < 2^47) (hi : sp.toNat < 2^47)
    (start : j ≤ k) (le : k ≤ l)
    (cov : Kernel.Spec.Execution.CoveredPrefix e sig b l)
    (away : ProcessView.Away (Kernel.Spec.Execution.traceWith e sig b) i j l)
    (user : ProcessView.User (Kernel.Spec.Execution.traceWith e sig b) l i) :
    let c := Kernel.Spec.Execution.traceWith e sig b l
    FreshReturn i ip sp c ∧ ProcessView.Unchanged i a c ∧ FreshFlags c ∧ FetchClear c := by
  have usr := (ProcessBoundary.visit p.boot cov user).2.user.cpu.ready.slot.user.cpl
  obtain ⟨o,d,z,low,high,path,out⟩ := installByUser p kernel allowed pick s.ready le usr
  exact (s.installed out path).land out.landing lo hi (by omega) (by omega) cov away user

end Kernel.Proofs.Direct.ProcessSwitch
