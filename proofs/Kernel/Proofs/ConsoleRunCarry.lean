import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.HighCertTrap
import Kernel.Proofs.EntryRestoreHandoffMap

namespace Kernel.Proofs.Direct.Console.Payload
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Elf EntryRestore EntryRestore.Rep
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
  {b c : PlatformState} {i j n : Nat} {Q : View → Prop}

theorem carry (steps : Span e sig P i b j c)
    (rep : ∀ {k a d o}, P k a d o → MacLog.Replays e (raiseSignal (sig k) a))
    (back : FlowCert.DmaBacked b.cpu.external) : FlowCert.DmaBacked c.cpu.external := by
  refine steps.fold (fun _ a => FlowCert.DmaBacked a.cpu.external) back ?_
  intro k a d o prev edge check p hp
  exact SlotModel.HighCert.replayPresent edge (rep check) p (prev p hp)

variable [Kernel.Proofs.NetworkConfig]

theorem timedBacked (step : Handoff.Timed w e sig n i b Q j c)
    (back : FlowCert.DmaBacked b.cpu.external) : FlowCert.DmaBacked c.cpu.external :=
  carry step.path (fun g => (RunMac.quiet g.1).replay) back

end Kernel.Proofs.Direct.Console.Payload
