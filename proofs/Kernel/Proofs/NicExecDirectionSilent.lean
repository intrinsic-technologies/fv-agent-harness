import Kernel.Proofs.NicExecDirectionBar
import Kernel.Proofs.ColdGuardPagingNicSilent

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86.Machine Kernel.Proofs.Checked.Ena Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
open RunIngress
set_option autoImplicit false
set_option maxHeartbeats 250000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i j : Nat}

theorem RetryLog.silent (log : RetryLog w e sig i b j c)
    (active : ∃ q : NicAdmin.Probe, q.Active b) : Span e sig NicAdmin.Silent i b j c := by
  obtain ⟨q,h⟩ := active
  rcases log with quiet | ⟨k,a,quiet,write⟩
  · exact (h.quiet_span quiet).2.2
  · obtain ⟨pending,_,path⟩ := h.quiet_span quiet
    exact path.trans (write.silent ⟨q,pending⟩)

theorem ThroughReset.silent (log : ThroughReset w e sig i b j c)
    (active : ∃ q : NicAdmin.Probe, q.Active b) : Span e sig NicAdmin.Silent i b j c := by
  obtain ⟨k,a,l,d,clear,write,rest⟩ := log
  obtain ⟨q,h⟩ := active
  have quiet : Span e sig (Quiet w e sig) i b k a := clear.map fun _ _ _ _ _ u => u.1
  obtain ⟨pending,_,path⟩ := h.quiet_span quiet
  exact path.trans ((write.silent ⟨q,pending⟩).trans rest)

theorem BootThroughReset.silent (log : BootThroughReset w e sig i b j c)
    (active : ∃ q : NicAdmin.Probe, q.Active b) : Span e sig NicAdmin.Silent i b j c :=
  log.toThroughReset.silent active

private theorem reset_with_prefix {k : Nat} {a : PlatformState} {next : Addr}
    (prefixPath : Span e sig (Quiet w e sig) i b k a)
    (cmd : ResetWrite w e sig next k a j c)
    (safe : ∀ {n x}, Span e sig (Quiet w e sig) i b n x →
      Span e sig (BootCheck e sig) i b n x ∧ x.nic.dev.ctrl.txPending = []) :
    Span e sig (BootCheck e sig) i b j c := by
  obtain ⟨n,x,o,rfl,path,_,_,edge,ret⟩ := cmd.issued.last
  obtain ⟨hist,idle⟩ := safe (prefixPath.trans (path.map fun _ _ _ _ _ step => step.quiet))
  have one : o.mmioWrites = [⟨Reg.devCtl,1⟩] := ret.trigger (by decide)
  exact hist.snoc edge (BootInputsAt.begin_reset edge ret.ram
    (by rw [(raised_fields (sig n) x).1]; exact idle) one)

theorem RetryLog.bootSpan (log : RetryLog w e sig i b j c)
    (active : ∃ q : NicAdmin.Probe, q.Active b) : Span e sig (BootCheck e sig) i b j c := by
  obtain ⟨q,h⟩ := active
  rcases log with quiet | ⟨k,a,quiet,write⟩
  · exact h.bootSpan quiet
  · exact reset_with_prefix quiet write fun path =>
      ⟨h.bootSpan path,(h.quiet_span path).1.pending_empty⟩

theorem BootThroughReset.bootSpan (log : BootThroughReset w e sig i b j c)
    (active : ∃ q : NicAdmin.Probe, q.Active b) : Span e sig (BootCheck e sig) i b j c := by
  obtain ⟨k,a,l,d,clear,write,_,rest⟩ := log
  obtain ⟨q,h⟩ := active
  have quiet : Span e sig (Quiet w e sig) i b k a := clear.map fun _ _ _ _ _ u => u.1
  exact (reset_with_prefix quiet write fun path =>
    ⟨h.bootSpan path,(h.quiet_span path).1.pending_empty⟩).trans rest

theorem BootThroughReset.bootSpanOfQuiet (log : BootThroughReset w e sig i b j c)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (idle : EgressRun.Unposted b.nic.dev)
    (safe : ∀ {k x}, Span e sig (Quiet w e sig) i b k x → Span e sig (BootCheck e sig) i b k x) :
    Span e sig (BootCheck e sig) i b j c := by
  obtain ⟨k,a,l,d,clear,write,_,rest⟩ := log
  have quiet : Span e sig (Quiet w e sig) i b k a := clear.map fun _ _ _ _ _ u => u.1
  exact (reset_with_prefix quiet write fun path =>
    ⟨safe path,(unpostedThrough path dma idle).2.1⟩).trans rest

end Kernel.Proofs.Direct.NicExec
