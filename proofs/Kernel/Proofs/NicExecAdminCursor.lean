import Kernel.Proofs.NicExecCounters
import Kernel.Proofs.RunMacBar
import Kernel.Proofs.NicAdminProbeSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ b c : PlatformState} {i j : Nat}

theorem flowIssued (path : Span e sig (FlowCert.Guarded w e sig) i b j c)
    (ring : c.cpu.CPL = 0) : Span e sig (RunMac.Issued e sig) i b j c := by
  induction path with
  | zero => exact .zero _ _
  | snoc _ edge q ih => exact (ih q.1.ring).snoc edge ⟨.flow q,ring⟩

theorem pagesSilent (path : Span e sig (FlowCert.Guarded w e sig) i b j c)
    (start : DmaCold.Ready b) : Span e sig NicAdmin.Silent i b j c := by
  refine (path.fold (fun t x => x.nic.dev = NicAdmin.ResetPhase.released.device ∧
    Span e sig NicAdmin.Silent i b t x) ⟨start.dev,.zero _ _⟩ ?_).2
  rintro t x y obs ⟨dev,prior⟩ edge check
  obtain ⟨_,_,mem,_⟩ := cpu_retirement edge
  obtain ⟨after,_,silent,_⟩ := NicAdmin.ResetPhase.idle_step (r := .released)
    edge mem (by rw [(raised_fields (sig t) x).1,dev]) check.1.live.quiet.2.2
  exact ⟨after,prior.snoc edge (NicAdmin.silent_raise _ silent)⟩

end Kernel.Proofs.Direct.NicExec
