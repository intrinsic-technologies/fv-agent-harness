import Kernel.Proofs.RunServiceEmpty
import Kernel.Proofs.RunServicePreparing
import Kernel.Proofs.NicBarSlotLive
import Kernel.Proofs.FlowCertFollow
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Rx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

structure Idle (x : PlatformState) : Prop where
  dma : x.nic.cfg.dma = c6iMetalLayout.nicDma
  empty : RxEmpty x.nic.dev
  enabled : RunService.Enabled x.nic.dev
  idle : DmaRun.BootIdle x.nic.dev
  programmed : RunService.Programmed x.nic.cfg x.nic.dev x.cpu.external

def stage (w : InitialWorld) : FlowCert.Phase w where
  pre := Idle
  kept p := Resume.StableByte w p ∨ Window 0x1605000 8192 p
  scratch := by
    rintro p (h|h)
    · exact h.1
    · rw [InterruptFrame.inside]
      unfold Window at h
      omega
  raise := by
    intro b h s
    have eq := (raised_fields s b).1
    exact ⟨by rw [eq]; exact h.dma,by rw [eq]; exact h.empty,by rw [eq]; exact h.enabled,
      by rw [eq]; exact h.idle,by rw [eq,(raised_fields s b).2.2.2.2.1]; exact h.programmed⟩
  tick := by
    intro e b t c o h step svc bar
    obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (svc.exactStep.symm.trans step.retire)
    have empty : RunService.UnpostedRx b.nic.dev :=
      ⟨h.empty.queue,h.empty.pool,h.empty.pending,h.empty.backlog⟩
    have programmed := h.programmed.frame (bar.mono fun _ hp => hp.bar b.nic.cfg)
      (fun busy => (busy h.idle.admin).elim)
    obtain ⟨unposted,en,mem,idle,after⟩ :=
      RunService.before_post e (x := b) t h.dma empty h.enabled svc.quiet.2.2 h.idle programmed
    refine ⟨⟨h.dma,⟨unposted.queue,unposted.pool,unposted.pending,unposted.backlog⟩,en,idle,after⟩,?_⟩
    rintro p (stable|ring)
    · exact svc.frame p stable.2
    · exact mem p ring

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b x y : PlatformState} {o : StepObs}

theorem sameRoot (edge : Edge e sig i x y o) (chk : FlowCert.Tracked w e sig i x y o) :
    y.cpu.CR3 = x.cpu.CR3 := by
  have root : (raiseSignal (sig i) x).cpu.CR3 = x.cpu.CR3 :=
    (raised_fields (sig i) x).2.2.2.2.2.2.2.1
  cases chk.evidence with
  | enter trip => rw [trip.enter.cpu]; exact root
  | leave trip => rw [trip.leave.cpu]; exact root
  | ordinary ready back clear cert mt =>
    cases cert with
    | @issue _ _ _ pc op site ip guard _ =>
      have ha := ready.raise (sig i)
      have atPc : (raiseSignal (sig i) x).cpu.RIP = pc :=
        (congrArg View.pc (view_raise (sig i) x)).trans (mt.pc.trans ip)
      have localOp : Local op := by
        intro u v m g
        exact site.elim (fun s => s.stable m g) (fun s => s.stable m g)
      have g := (localOp mt guard).1
      obtain ⟨t,issue⟩ := FlowCert.ordinaryStep (op := op) ha
        ((raised_fields (sig i) x).2.2.2.2.1.symm ▸ back)
        clear (atPc.symm ▸ site) (by rw [view_raise]; exact g)
      obtain ⟨rfl,rfl⟩ := PlatformStepResult.next.inj (edge.symm.trans issue.step.retire)
      exact (congrArg (fun s => s.CR3) issue.raw.fixed).trans root

theorem scheduled (pre : RunService.Scheduled e sig b i x)
    (path : Span e sig (FlowCert.Tracked w e sig) i x j y) :
    RunService.Scheduled e sig b j y ∧ y.cpu.CR3 = x.cpu.CR3 := by
  refine path.fold (fun k a => RunService.Scheduled e sig b k a ∧ a.cpu.CR3 = x.cpu.CR3)
    ⟨pre,rfl⟩ ?_
  intro k a c obs h edge tracked
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  exact ⟨h.1.next bus,(sameRoot edge tracked).trans h.2⟩

end Kernel.Proofs.Direct.NicBar.Rx
