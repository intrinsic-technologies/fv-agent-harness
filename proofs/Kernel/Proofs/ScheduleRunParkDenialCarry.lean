import Kernel.Proofs.NetRunPendingDenialFaultJoin
import Kernel.Proofs.ScheduleRunParkPending
import Kernel.Proofs.ScheduleRunParkInstall
import Kernel.Proofs.ScheduleRunParkStrong
import Kernel.Proofs.RunGuardAnswerSurvivorTyped
import Kernel.Proofs.NicAdminMacStrongRows

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick StrongCosted strongAfter familyPoll ScanStop)
open NetRun.DenialVisit (Waiting Answer AnswerFrom Transfer)
open BootPair (VisitAt)
open SlotModel.NetRun.Denial (PendingAll)
open SlotModel.Schedule (roundSlot retryWrite wakeRam wake_outside Rechecked
  retryTailCost retryIndex Tried stateWord AtPop)
open SlotModel.SysTransition (slotNum procWord)
open SlotModel.FaultDispatch (RetryRestoredAt)
open SlotModel.FaultDispatch.PrepCleanup (RootRich)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x a y z c : PlatformState} {k j l first n m : Nat} {ret : Addr}
  {u : Option (Fin 16)} {v : Fin 16} {idle flag : Bool}

def KeepsWaiting (x y : PlatformState) : Prop :=
  ∀ v, Waiting x v → Waiting y v

theorem KeepsWaiting.trans (h : KeepsWaiting x y) (next : KeepsWaiting y z) :
    KeepsWaiting x z := fun q old => next q (h q old)

theorem KeepsWaiting.park (fr : Frame ParkOutside x.cpu.external y.cpu.external) :
    KeepsWaiting x y :=
  fun q old => old.all (PendingAll.park fr) ((ParkOutside.state fr q).trans old.1)

theorem KeepsWaiting.inputs (fr : Frame Inputs x.cpu.external y.cpu.external) :
    KeepsWaiting x y :=
  KeepsWaiting.park (fr.mono fun _ hp => hp.1)

theorem KeepsWaiting.kernel (h : KeepsWaiting x y) (act : traceWith e sig b k = x)
    (priv : y.cpu.CPL = 0) : AnswerFrom (traceWith e sig b) k l y := by
  intro q old _
  rw [act] at old
  exact Answer.kernel priv (h q old)

variable [Kernel.Proofs.NetworkConfig]

theorem ParkHandler.keepsWaiting (h : ParkHandler w e sig b u ret idle first n flag k x j a)
    (out : ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) x.cpu.external 14)
      j a m l y)
    (done : RetryRestoredAt w e idle first n ret flag u y z)
    (fr : Frame Inputs (if retryWrite z.cpu.external (roundSlot first n) z.cpu.GPR[0] then
      wakeRam z.cpu.external (roundSlot first n) z.cpu.GPR[0] else z.cpu.external)
      c.cpu.external) : KeepsWaiting x c := by
  have dispatch : Frame ParkOutside x.cpu.external a.cpu.external :=
    h.outside.mono fun _ hp => ParkOutside.dispatch idle hp
  have restore : Frame ParkOutside y.cpu.external z.cpu.external :=
    done.frame.mono fun _ hp => ParkOutside.retry idle hp
  intro q old
  refine old.all (h.pendingThroughWake out done fr) ?_
  have atHandler := (ParkOutside.state dispatch q).trans old.1
  have atReturn := (out.preserved q (live_of_runnable atHandler)).state.trans atHandler
  have atCheck := (ParkOutside.state restore q).trans atReturn
  split at fr
  · rename_i write
    have ne : q ≠ roundSlot first n := by
      rintro rfl
      exact absurd (atCheck.symm.trans write.1) (by decide)
    exact (ParkWake.other (wake_outside fr) ne).state.trans atCheck
  exact (stateWord.frame fr q).trans atCheck

end Kernel.Proofs.Direct.RunGuardCold
