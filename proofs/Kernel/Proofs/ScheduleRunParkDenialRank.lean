import Kernel.Proofs.ScheduleRunParkDenialInstall
import Kernel.Proofs.RunGuardAnswerPending

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (StrongTick StrongCosted strongAfter familyPoll ScanStop)
open NetRun.DenialVisit (Waiting Answer AnswerFrom Transfer)
open BootPair (VisitAt)
open Assembly.Slice (UserResources PeerFrame)
open SlotModel (KernelState)
open SlotModel.Schedule (roundSlot stateWord)
open SlotModel.SysTransition (CanResume)
open NetRun.DenialVisit (using_of_user)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x c z : PlatformState} {k l cost t total : Nat} {i v : Fin 16} {ret : Addr}
  {u : Option (Fin 16)}

theorem RejectedDecision.waitingAt
    (d : RejectedDecision w e sig b i ret k x cost t z total l c)
    (old : Waiting x v) (now : Transport.live ProcessRun.lm (traceWith e sig b l) v) :
    Waiting c v := by
  rw [d.actual] at now
  obtain ⟨ne,live⟩ := (d.live v).mp now
  exact old.other ne d.pending ((d.peerWord ne live).trans old.1)

end Kernel.Proofs.Direct.RunGuardCold
