import Kernel.Proofs.NetRunReadyStep
import Kernel.Proofs.HighCertTrapPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Ready
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {b c : PlatformState} {o : StepObs} {s ret : Addr} {x y : View} {Q : View → Prop}

abbrev Ordinary := HighCert.TrapSecure (fun _ => False) (fun _ _ => False)

def PollEdge (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => Ordinary w e sig i b c o ∨ PhaseEdge w e sig i b c o

namespace PollEdge
variable (h : PollEdge w e sig i b c o)
include h

theorem edge : Edge e sig i b c o := by
  rcases h with ordinary | irq | ⟨_,step⟩
  · exact ordinary.edge
  · exact (show Ordinary w e sig i b c o from .pause irq).edge
  · exact step.edge

theorem replays : MacLog.Replays e (raiseSignal (sig i) b) :=
  h.elim HighCert.TrapSecure.replays PhaseEdge.replays

theorem present : Direct.HighCert.Backing b.cpu.external c.cpu.external :=
  HighCert.replayPresent h.edge h.replays

end PollEdge

end Kernel.Proofs.Direct.SlotModel.NetRun.Ready
