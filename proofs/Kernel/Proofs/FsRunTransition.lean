import Kernel.Proofs.FsRunPreserve
import Kernel.Proofs.UserRunAdvance
import Kernel.Proofs.RegistryNmi
import Kernel.Proofs.SysTransitionDelivery

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FsRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d z : PlatformState} {j k : Nat} {i : Fin 16} {o r : StepObs}
  {ip sp : Addr} {owner : Owners}

theorem RuntimeTables.at_dispatch (inv : RuntimeTables w (traceWith e sig b j).cpu.external)
    (entry : SlotModel.SysTransition.AtDispatchEntry w e sig b j i ip k c) :
    RuntimeTables w c.cpu.external ∧ SameChannels (traceWith e sig b j).cpu.external c.cpu.external :=
  ⟨inv.frame (entry.frame.mono fun _ => Records.input),
    TableBytes.channels (entry.frame.mono fun _ hp => hp.records.input)⟩

end Kernel.Proofs.Direct.FsRun
