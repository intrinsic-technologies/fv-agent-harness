import Kernel.Proofs.DwordCompareWriteHistory
import Kernel.Proofs.Assembly
import Kernel.Proofs.ScheduleRunIretReady
import Kernel.Proofs.ScheduleRunSwitchPlan
import Kernel.Proofs.RunNmiAtUser

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Registry (LaunchStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Fin 16}
  {b a c d : PlatformState} {k l : Nat} {o r : StepObs} {p : Addr} {root : Option (Fin 16)}

theorem Resources.control (h : Resources a.cpu.external)
    (step : Direct.Schedule.Control w e sig k a c o) : Resources c.cpu.external :=
  h.nic step.ready.world (step.frame.mono fun _ hp => hp.1.2)

theorem Resources.launchSpan (h : Resources a.cpu.external) (hw : valid w)
    (path : Span e sig (LaunchStep w e sig) k a l c) :
    Resources c.cpu.external := by
  apply path.fold (fun _ z => Resources z.cpu.external) h
  intro _ _ _ _ old edge step
  rcases step with kernel | control
  · exact old.kernel hw edge kernel
  exact old.control control

theorem Resources.iret (h : Resources a.cpu.external) (hw : valid w)
    (path : Span e sig (Direct.Schedule.UserReturn.CheckedReturn w e sig) k a l c) :
    Resources c.cpu.external :=
  h.launchSpan hw (path.map fun _ _ _ _ _ step => step.imp_right And.left)

theorem Resources.sysret (h : Resources a.cpu.external) (hw : valid w) {flags : Addr}
    (path : Span e sig (ExitStep w e sig i flags) k a l c) :
    Resources c.cpu.external := by
  apply path.fold (fun _ z => Resources z.cpu.external) h
  intro _ _ _ _ old edge step
  rcases step with kernel | ret
  · exact old.kernel hw edge kernel
  exact old.nic hw (ret.stable.mono fun _ hp => hp.1)

omit [Kernel.Proofs.NetworkConfig] in
theorem layoutByte.userStable (hp : layoutByte p) (i : Fin 16) : UserRun.Stable i p := by
  left
  change 0x200000 ≤ p.toNat ∧ p.toNat < 0x1200000
  have := hp.bounds
  omega

theorem Resources.userSpan (h : Resources a.cpu.external)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k a l c)
    (out : Assembly.User w e sig b l c i) : Resources c.cpu.external := by
  have fr := path.fold (fun _ z => Frame (UserRun.Stable i) a.cpu.external z.cpu.external)
    (Frame.refl _) (fun _ _ _ _ prev _ step => prev.trans step.frame)
  have low : Frame layoutByte a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => hp.userStable i
  refine ⟨h.layout.frame (low.mono fun _ => .inl),h.data.frame (low.mono fun _ => .inr),
    ?_,out.system.memory.slots⟩
  intro q hq
  change (peek c.cpu.external q).isSome = true
  rw [fr q (.inr (.inr (.inr (.inl hq))))]
  exact h.pool q hq

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
