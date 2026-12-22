import Kernel.Proofs.NicExecHostStart
import Kernel.Proofs.ServiceBootConfig

namespace Kernel.Proofs.Direct
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution RunIngress

set_option autoImplicit false
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model b c : PlatformState} {i j : Nat} {P : Check}

private theorem span_duration (path : Span e sig P i b j c) :
    b.stepNum + j = c.stepNum + i := by
  induction path with
  | zero => rfl
  | snoc _ edge _ ih =>
    have := edge.timing.1
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem NicAdmin.Attr.HostCall.bootSpan (out : NicAdmin.Attr.HostCall w e sig model b j c)
    (idle : b.nic.dev.ctrl = {}) (path : Span e sig P i b j c) :
    Span e sig (BootCheck e sig) i b j c := by
  obtain ⟨_,_,cfg,_,early,_⟩ := out.history
  obtain ⟨_,_,entered,bar,_⟩ := cfg.history
  obtain ⟨s,quiet⟩ := entered.prologuePath
  have pre := (BootCheck.passive quiet idle (fun h => h.tracked.quiet.2.2)).1
  have mid := NicBar.aenqStores.bootSpan bar entered.ready cfg.ready entered.pc entered.base
    cfg.pc (by rw [entered.cold.dev]; rfl)
  have post := BootCheck.afterReset early.path cfg.cold (fun h => h.1.1.live.quiet.2.2)
  have full := (pre.trans mid).trans post
  have same : s = i := by
    have left := span_duration full
    have right := span_duration path
    omega
  exact same ▸ full

theorem PortCodec.AtHost.bootSpan (out : PortCodec.AtHost w e sig model i b j c) :
    Span e sig (BootCheck e sig) i b j c := by
  refine out.call.bootSpan ?_ out.path
  obtain ⟨⟨_,_,_,_,_,_,_,post,_⟩,_,_,_,_,_,_,offline⟩ := out.entry
  rcases post.exit with ⟨branch,pc⟩ | ⟨_,_,_,_,_,report⟩
  · rcases branch.exit with ⟨_,_,_,_,_,_,_,_,init⟩ | ⟨_,_,fail⟩
    · rw [init.device.dev]
      rfl
    · exact absurd (pc.symm.trans fail) (by decide)
  · rw [offline report.pc]
    rfl

end Kernel.Proofs.Direct
