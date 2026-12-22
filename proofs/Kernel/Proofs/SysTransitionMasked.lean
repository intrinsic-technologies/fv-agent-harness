import Kernel.Proofs.SysTransitionGetpid
import Kernel.Proofs.RunNmiMasked
import Kernel.Proofs.SysTransitionResume
import Kernel.Proofs.UserRunDebug

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun (lm field boot_now)
open Kernel.Proofs.Direct.Schedule (procTF)
open Kernel.Proofs.Direct.SlotModel.Schedule (HeldBytes Restored Popped flagsRam)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {j k l n t u : Nat} {b c d a : PlatformState} {i : Fin 16} {v : Fin 256}
  {ip entry sp ret fl : Addr} {o : StepObs} {x y z : View}

theorem PidVisit.firstPid (p : PidVisit w e sig b j n 0 ip l d) :
    field (traceWith e sig b j) 0 lm.procPidOff = 1 := by
  have origin := p.issued.start.origin
  exact (boot_now (origin.roles.boot 0 (.inl origin.runnable) (by decide)).1).pid

end Kernel.Proofs.Direct.SlotModel.SysTransition
