import Kernel.Proofs.FileExecEntry
import Kernel.Proofs.ProcessFilesPhysical

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Exec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (PidStep)
open SlotModel.SysTransition.Driver
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}

theorem frontSpan {cost : Nat} {post : View → View → Prop}
    (ans : Front w e sig b j i ip cost post t c) :
    Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) t c := by
  obtain ⟨_,_,pre,_,_,_,body,_⟩ := ans
  exact (pre.map (Q := PidStep w e sig) fun _ _ _ _ _ h => .inl h).trans
    ((Framed.Step.path body).map fun _ _ _ _ _ h => .inr h)

end Kernel.Proofs.Direct.ProcessFiles.Exec
