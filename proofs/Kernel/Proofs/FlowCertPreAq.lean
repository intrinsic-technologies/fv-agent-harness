import Kernel.Proofs.FlowCertAdminBar
import Kernel.Proofs.NicAdminProbeSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions NicAdmin
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i j : Nat} {o : StepObs}

def PreAq (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k x y z => NicExec.Guarded w e sig k x y z ∨ Guarded w e sig k x y z ∨
    LoadCheck w e sig k x y z

theorem PreAq.read (chk : PreAq w e sig i b c o) : ReadCheck w e sig i b c o :=
  chk.imp id fun rest => rest.imp id Or.inl

theorem PreAq.live (chk : PreAq w e sig i b c o) : Live.Tracked w e sig i b c o :=
  chk.elim (fun g => g.1.tracked) fun rest => rest.elim (fun g => g.1.live) loadTracked

theorem PreAq.retiredBar (chk : PreAq w e sig i b c o) :
    ∃ m, retiredMemory e (raiseSignal (sig i) b) = some m ∧
      Frame b.nic.cfg.bar0Range.contains b.cpu.external m := by
  have quiet (q : NicExec.Quiet w e sig i b c o) :
      ∃ m, retiredMemory e (raiseSignal (sig i) b) = some m ∧
        Frame b.nic.cfg.bar0Range.contains b.cpu.external m := by
    obtain ⟨m,eq,fr⟩ := q.retired
    exact ⟨m,eq,fr.mono fun _ hp => .inr hp⟩
  rcases chk with cpu | flow | pause | ⟨_,_,load⟩
  · exact quiet cpu.1
  · obtain ⟨t,bus,fr⟩ := flow.1.retiredBar
    exact ⟨_,bus.ram,fr⟩
  · exact quiet pause.quiet
  · exact ⟨_,load.retired,.refl _⟩

theorem PreAq.bar (chk : PreAq w e sig i b c o) (edge : Edge e sig i b c o)
    (pre : Service.Precise w b) :
    Frame (Service.Shadow.Rest b.nic.cfg) b.cpu.external c.cpu.external := by
  obtain ⟨t,bus,eq,_⟩ := cpu_retirement edge
  obtain ⟨m,ret,fr⟩ := chk.retiredBar
  exact barAfterRetire edge pre bus (Option.some.inj (ret.symm.trans eq) ▸ fr)

theorem preAqBar (path : Span e sig (PreAq w e sig) i b j c) (pre : Service.Precise w b) :
    c.nic.cfg = b.nic.cfg ∧ Frame (Service.Shadow.Rest b.nic.cfg)
      b.cpu.external c.cpu.external := by
  refine (path.fold (fun _ a => Service.Precise w a ∧ a.nic.cfg = b.nic.cfg ∧
    Frame (Service.Shadow.Rest b.nic.cfg) b.cpu.external a.cpu.external)
      ⟨pre,rfl,.refl _⟩ ?_).2
  rintro _ x y obs ⟨precise,cfg,kept⟩ edge check
  have fr := check.bar edge precise
  rw [cfg] at fr
  exact ⟨check.live.precise,check.live.cfg.trans cfg,kept.trans fr⟩

end Kernel.Proofs.Direct.FlowCert
