import Kernel.Proofs.FlowCertGuardFollow
import Kernel.Proofs.NicBarAenq

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {b c : PlatformState} {i j : Nat} {o : StepObs}

theorem Tracked.retiredBar (chk : Tracked w e sig i b c o) :
    ∃ t, BusStep e (raiseSignal (sig i) b) t ∧
      Frame b.nic.cfg.bar0Range.contains b.cpu.external t.external.ram := by
  cases chk.evidence with
  | enter trip =>
    have save := Nmi.enter_frame e (raiseSignal (sig i) b)
    rw [(raised_fields (sig i) b).2.2.2.2.1] at save
    refine ⟨_,trip.uniformEnter.1,save.mono ?_⟩
    intro p hp
    have lo := hp.1
    change b.nic.cfg.mmioBase.toNat ≤ p.toNat at lo
    rw [Service.bar_base] at lo
    change 0xa8000000 ≤ p.toNat at lo
    rw [InterruptFrame.inside]
    omega
  | @leave k _ _ _ _ _ trip =>
    refine ⟨_,trip.uniformLeave.1,?_⟩
    change Frame _ b.cpu.external (raiseSignal (sig (k+1)) b).cpu.external
    rw [(raised_fields (sig (k+1)) b).2.2.2.2.1]
    exact Frame.refl _
  | ordinary ready back clear cert mt =>
    cases cert with
    | @issue _ _ _ pc op site ip guard _ =>
      have atPc : (raiseSignal (sig i) b).cpu.RIP = pc :=
        (congrArg View.pc (view_raise (sig i) b)).trans (mt.pc.trans ip)
      have localOp : Local op := by
        intro u v m g
        exact site.elim (fun s => s.stable m g) (fun s => s.stable m g)
      obtain ⟨t,issue⟩ := ordinaryStep (op := op) (ready.raise (sig i))
        ((raised_fields (sig i) b).2.2.2.2.1.symm ▸ back) clear (atPc.symm ▸ site)
        (by rw [view_raise]; exact (localOp mt guard).1)
      have frame := issue.bar
      rw [(raised_fields (sig i) b).1,(raised_fields (sig i) b).2.2.2.2.1] at frame
      exact ⟨t,issue.step,frame⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem barAfterRetire {t : BusCpu} (edge : Edge e sig i b c o) (pre : Service.Precise w b)
    (step : BusStep e (raiseSignal (sig i) b) t)
    (fr : Frame b.nic.cfg.bar0Range.contains b.cpu.external t.external.ram) :
    Frame (Service.Shadow.Rest b.nic.cfg) b.cpu.external c.cpu.external := by
  obtain ⟨state,_⟩ := PlatformStepResult.next.inj (edge.symm.trans step.retire)
  let x := raiseSignal (sig i) b
  have current : Service.Shadow.Ready x.nic.cfg x.nic.dev t.external.ram := by
    unfold x
    rw [(raised_fields (sig i) b).1]
    exact pre.ready.frame (fr.mono (Service.poll_bar _))
  have serviced : Frame (Service.Shadow.Rest x.nic.cfg) t.external.ram
      (complete e x t).1.cpu.external :=
    (current.service (e.nicInput x.stepNum) (e.rxFrames x.stepNum)).1
  have cfg : x.nic.cfg = b.nic.cfg := congrArg NicState.cfg (raised_fields (sig i) b).1
  rw [cfg] at serviced
  rw [state]
  exact Frame.trans (fr.mono fun _ hp => hp.1) serviced

theorem Tracked.bar (chk : Tracked w e sig i b c o) (edge : Edge e sig i b c o)
    (pre : Service.Precise w b) :
    Frame (Service.Shadow.Rest b.nic.cfg) b.cpu.external c.cpu.external := by
  obtain ⟨t,step,fr⟩ := chk.retiredBar
  exact barAfterRetire edge pre step fr

theorem barThrough (path : Span e sig (Guarded w e sig) i b j c)
    (pre : Service.Precise w b) :
    c.nic.cfg = b.nic.cfg ∧ Frame (Service.Shadow.Rest b.nic.cfg)
      b.cpu.external c.cpu.external := by
  refine (path.fold (fun _ a => Service.Precise w a ∧ a.nic.cfg = b.nic.cfg ∧
    Frame (Service.Shadow.Rest b.nic.cfg) b.cpu.external a.cpu.external)
      ⟨pre,rfl,.refl _⟩ ?_).2
  rintro _ x y obs ⟨precise,cfg,kept⟩ edge check
  have fr := check.1.bar edge precise
  rw [cfg] at fr
  exact ⟨check.1.live.precise,check.1.live.cfg.trans cfg,kept.trans fr⟩

end Kernel.Proofs.Direct.FlowCert
