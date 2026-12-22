import Kernel.Proofs.NetRunPendingDenialFaultJoin
import Kernel.Proofs.RunGuardFaultWaiting
import Kernel.Proofs.UserFaultWaitingFacts
import Kernel.Proofs.ScheduleRunParkStrong
import Kernel.Proofs.FlowCertAssemblyResourceExit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser StrongTick StrongCosted ScanStop strongAfter)
open SlotModel.Schedule (stateWord HeldBytes ParkedBytes)
open NetRun.DenialVisit (Waiting Answer UsingSlot Transfer cleanupWaiting using_of_user)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {i v : Fin 16} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem waitingHeld {a c : PlatformState}
    (fr : Frame (HeldBytes v) a.cpu.external c.cpu.external) (h : Waiting a v) : Waiting c v :=
  ⟨((fr.mono (Q := ParkedBytes v) fun _ hp => SlotModel.Schedule.HeldBytes.ofParked hp).load
    (n := 32) (SlotModel.Schedule.ParkedBytes.state v)).trans h.1,h.2.held fr⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem idt_ne_lstar (j : Fin 32) : Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries j ≠ Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip :=
  (by decide +kernel : ∀ j : Fin 32, Kernel.Spec.PinnedKernel.pinnedKernel.idtEntries j ≠ Kernel.Spec.PinnedKernel.pinnedKernel.lstarRip) j

abbrev FaultVisit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b x : PlatformState) (k : Nat) : Resume.Post := fun l z =>
  ScanStop w e sig b l z ∧ ∀ v, Waiting x v → ¬ UsingSlot x v →
    (∀ t, k ≤ t → t ≤ l → Transport.live ProcessRun.lm (traceWith e sig b t) v) → Answer z v

end Kernel.Proofs.Direct.RunGuardCold
