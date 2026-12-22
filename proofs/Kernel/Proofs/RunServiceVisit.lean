import Kernel.Proofs.RunServiceGuard
import Kernel.Proofs.ScheduleRunVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunService
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.Schedule (Visit VisitStep FreshStep current successor change_to_user)
open SlotModel.SysTransition (AtSchedule slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {h k j t : Nat} {o : StepObs} {i : Fin 16}
  {ip sp : Addr}

theorem QuietCpu.fresh (s : FreshStep w e sig k x y o) : QuietCpu e sig k x y o :=
  s.checked.elim (fun r => .kernel r) fun r => .control r.1 r.2.1

theorem QuietCpu.visit (env : EnvValid c6iMetalLayout e) (s : VisitStep w e sig i k x y o) :
    QuietCpu e sig k x y o :=
  s.elim (fun p => .change env p.check) fun p => .fresh p

theorem GuardedCpu.recordedChange (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (s : Registry.PC.protect (Schedule.Recorded e sig (Schedule.ChangeDetail w e sig i))
      k x y o) : GuardedCpu w e sig k x y o :=
  .change hw env s.1.1.check s.1.2.safe

theorem GuardedCpu.recordedFresh (hw : valid w)
    (s : Registry.PC.protect (Schedule.Recorded e sig (FreshStep w e sig)) k x y o) :
    GuardedCpu w e sig k x y o :=
  .iret hw s.1.1.checked s.1.2.safe

theorem GuardedCpu.recordedVisit (hw : valid w) (env : EnvValid c6iMetalLayout e)
    (s : Registry.PC.protect (Schedule.Recorded e sig (VisitStep w e sig i)) k x y o) :
    GuardedCpu w e sig k x y o :=
  s.1.1.elim (fun p => .change hw env p.check s.1.2.safe)
    fun p => .iret hw p.checked s.1.2.safe

theorem Unused.visit (a : Unused e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (VisitStep w e sig i) k x j y) : Unused e sig b j y :=
  a.through hb path fun step => (QuietCpu.visit hb.2.1 step).empty

end Kernel.Proofs.Direct.RunService
