import Kernel.Proofs.LoaderBoundaryColdRun
import Kernel.Proofs.LoaderBoundaryColdPrefix
import Kernel.Proofs.RegistryPCWipeInput
import Kernel.Proofs.RunGuardLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry.Wipe
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct Direct.KeyHandoff
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 240000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model z a b : PlatformState} {s i j : Nat}

theorem fromHandoff (hb : Booted pin w e model) (atI : traceWith e sig model j = b)
    (handoff : LoaderBoundary.AtHandoff w e sig model j b s z)
    (input : LoaderBoundary.ScrubInput w e sig model s z up i a)
    (seg : UserInstr.Segments b.cpu) (past : Console.PreUser (traceWith e sig model) j)
    (logs : Journals e sig model j) (sys : UserState.System b.cpu)
    (dbg : b.cpu.IA32_DEBUGCTL.extractLsb' 2 1 = 0)
    (dev : DmaRun.BootDevice e sig model up j b) :
    Resume.PlanCost e sig (Assembly.Tick w e sig model) 249 i a
      (BootPair.FirstVisit (Launched w e sig model up z i a)) := by
  have fields := handoff.fields
  exact fromScrubInput hb input (handoff.segments seg) (handoff.preUser atI past)
    (handoff.journals logs atI) (fields.1 sys) (by rw [fields.2.debugctl,dbg])
    (handoff.device hb dev)

end Kernel.Proofs.Registry.Wipe
