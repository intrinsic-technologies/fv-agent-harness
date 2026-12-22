import Kernel.Proofs.ProcessDescriptorsKeep
import Kernel.Proofs.SysTransitionReturnUser

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.SlotModel.SysTransition (ExitRecord)

variable {a' : KernelArtifact} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c a : PlatformState} {l u : Nat} {i : Fin 16} {f : Addr}

theorem Fixed.exitRecord (path : Span e sig (ExitRecord w e sig i f) l c u a)
    (seen : ∃ v ≤ l, (traceWith e sig b v).cpu.CPL = 3)
    (atL : traceWith e sig b l = c) (cov : CoveredPrefix e sig b l)
    (src : Fixed a' (traceWith e sig b) l) : Fixed a' (traceWith e sig b) u :=
  src.framed (P := Direct.Schedule.Recorded e sig (SlotModel.ExitStep w e sig i f))
    seen atL cov path fun s => ⟨s.2.roles,s.2.files⟩

end Kernel.Proofs.Direct.ProcessDescriptors
