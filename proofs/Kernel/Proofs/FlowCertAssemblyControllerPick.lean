import Kernel.Proofs.FlowCertAssemblyController
import Kernel.Proofs.ScheduleRunRoundEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

open Kernel.Spec.Elf
open SlotModel.SysTransition (slotNum PidVisit pidValue)
open SlotModel.Schedule (owner current modeAddr Parked)
variable {source : PlatformEnv} {start : PlatformState} {entry sp : Addr} {j m : Nat}

open SlotModel.Schedule (stateWord)
open SlotModel.SysTransition (AtSchedule)

structure ControllerPick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) (l : Nat) (y : PlatformState) : Prop where
  history : ∃ j ip,
    Span e sig (UserRun.UserEdge w e sig b 2) k x j (traceWith e sig b j) ∧
    PeerIssue w e sig b 2 j (traceWith e sig b j) ∧
    Span e sig (Tick w e sig b) (j+1) (traceWith e sig b (j+1)) l y ∧
    PidVisit w e sig b j 3 2 ip l y
  saved : SavedService w e sig b l y
  owned : owner y.cpu.external = (slotNum 2).setWidth 32
  answer : Parked 2 (ProcessRun.field x 2 ProcessRun.lm.procPidOff).toBitVec (pidValue x 2) y.cpu.external
  common : Commons w e sig b l y
  registered : RunService.Registration e sig b l y

theorem ControllerPick.scan (h : ControllerPick w e sig b k x l y) :
    SlotModel.Selected w e 2 y ∧ AtSchedule (view y) ∧
    current y.cpu.external = (slotNum 2).setWidth 32 ∧
    (∀ v : Fin 16, 3 ≤ v.val → stateWord y.cpu.external v = 0) ∧
    stateWord y.cpu.external 0 = 1 := by
  obtain ⟨_,_,_,_,_,p⟩ := h.history
  exact ⟨p.queued.selected,p.queued.answer.toAtSchedule,p.queued.currentWord,
    h.saved.empty,h.saved.parked.run⟩

end Kernel.Proofs.Direct.Assembly.Slice
