import Kernel.Proofs.AssemblyExecMixed
import Kernel.Proofs.AssemblyDriverFramedPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {j k l : Nat}

theorem ExecSpan.refusal (path : ExecSpan w e sig b j a k c) (hw : valid w)
    (span : Span e sig (SysTransition.Driver.Framed.Step w e sig) k c l d) :
    ExecSpan w e sig b j a l d := by
  have history := SysTransition.Driver.Framed.Step.path span
  refine history.fold (ExecSpan w e sig b j a) path ?_
  intro t x y obs prev edge hit
  have next := ExecEdge.low (b := b) hit.request.kernel edge (.inl (.inr hit)) hit.mxcsr
  exact ⟨.snoc prev.fresh edge next.fresh,prev.tables.trans next.tables,prev.data.trans next.data,
    fun _ => next.prior,fun old => next.mx (prev.mx old),fun p hp => next.backing p (prev.backing p hp),
    prev.memory.frame ((next.fresh.park hw).1.1.step.frame.mono fun _ hp => .inr (.inr hp))⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
