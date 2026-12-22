import Kernel.Proofs.ProcessDescriptorsPid
import Kernel.Proofs.SysTransitionGetpid

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.Direct.SlotModel.SysTransition (PidVisit)

variable {a' : KernelArtifact} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {j k l n : Nat} {i : Fin 16} {ip r : Addr}

theorem Fixed.scheduled
    (out : SlotModel.SysTransition.History.Scheduled w e sig b j i ip k a n r l c)
    (old : Fixed a' (traceWith e sig b) k) : Fixed a' (traceWith e sig b) l := by
  have le := out.entry.passage.fold (fun t _ => j ≤ t) (Nat.le_succ _)
    fun _ _ _ _ prev _ _ => Nat.le.step prev
  exact old.files_span ⟨j,le,out.entry.origin.entered.1⟩ out.entry.state out.entry.covered
    out.path fun hit => hit.files

theorem Fixed.pidVisit (h : PidVisit w e sig b j n i ip l d)
    (old : Fixed a' (traceWith e sig b) j) : Fixed a' (traceWith e sig b) l := by
  obtain ⟨_,_,path,out⟩ := h.route
  exact (Fixed.registry h.issued (path.map fun _ _ _ _ _ hit => hit.1) old).scheduled out

end Kernel.Proofs.Direct.ProcessDescriptors
