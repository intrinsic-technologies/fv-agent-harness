import Kernel.Proofs.SysTransitionFresh

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {k n : Nat} {ip : Addr}

theorem Origin.resume {s : TraceStates} {x y : View}
    (o : Origin s k i ip x) (pc : y.pc = 0x207070)
    (regs : y.regs = x.regs) (frame : Frame GuardBytes x.ram y.ram) :
    Origin s k i ip y :=
  ⟨o.entered,o.roles,o.runnable,o.current,o.guards.trans frame,regs.trans o.regs,pc⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
