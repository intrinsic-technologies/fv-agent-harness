import Kernel.Proofs.VisitWriteFreshLocalBody
import Kernel.Proofs.VisitWriteFreshLocalBlock
import Kernel.Proofs.AssemblyLocalRow
import Kernel.Proofs.EgressRunPassive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (BlockedAt PidStep)
open Kernel.Proofs.Direct.EgressRun (TxIndices)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {j k l : Nat} {i : Fin 16}

theorem queueTrace (hw : valid w)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (body : Span e sig (Tick w e sig b) k a l c) :
    Span e sig (RunService.GuardedCpu w e sig) (j+1) (traceWith e sig b (j+1)) l c :=
  (pre.map (Q := RunService.GuardedCpu w e sig) fun _ _ _ _ _ s => s.guarded hw).trans
    (body.map fun _ _ _ _ _ s => (s.park hw).2.2.2.2.1)

omit [Kernel.Proofs.NetworkConfig] in
theorem blockIndices (blocked : BlockedAt i c d) :
    Frame TxIndices c.cpu.external d.cpu.external := by
  apply (Blocked.blockOutside blocked.stored).mono
  intro q hq
  have := SlotModel.SysTransition.rax_nat i
  have := ProcessRun.field_nat i (off := 688) (by decide)
  unfold TxIndices Window at hq
  refine ⟨SlotModel.Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  unfold Window
  omega

end Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitWrite
