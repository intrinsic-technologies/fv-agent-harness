import Kernel.Proofs.NetRunPidSpan
import Kernel.Proofs.SysTransitionPidFirst
import Kernel.Proofs.ScheduleRunVisit

namespace Kernel.Proofs.Direct.NetRun
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i : Fin 16} {k j l t n : Nat} {p ip sp ret : Addr}

theorem BudgetBytes.switch (hp : BudgetBytes p) (i : Fin 16) :
    SlotModel.Schedule.ChangeBytes i p := by
  refine ⟨BudgetBytes.input hp,?_,?_,?_,?_⟩
  · unfold BudgetBytes Window at hp
    unfold Window
    omega
  · unfold BudgetBytes Window at hp
    unfold Window
    omega
  · unfold BudgetBytes Window at hp
    unfold Window
    omega
  · unfold BudgetBytes Window at hp
    unfold FxState.Save.region Window
    rw [FxState.slot_nat]
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem Uncharged.changed (h : Uncharged e sig b l c) (hb : Booted pin w e b)
    (path : Span e sig (Schedule.ChangeDetail w e sig i) l c t d)
    (out : SlotModel.Schedule.Changed w e i 0 c d) : Uncharged e sig b t d :=
  h.advance hb (path.map fun _ _ _ _ _ step => silent step.check.live.quiet.2.2)
    (out.frame.mono fun _ hp => BudgetBytes.switch hp i)

end Kernel.Proofs.Direct.NetRun
