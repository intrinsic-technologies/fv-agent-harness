import Kernel.Proofs.FlowCertTransportEarlyControl
import Kernel.Proofs.NicExecRssSchedule
import Kernel.Proofs.FlowCertTransportEarlyHost
import Kernel.Proofs.NicAdminSubmitPlan
import Kernel.Proofs.UserCopyRunBootEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open FlowCert
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

nic_direction FlowCert.queueClearPath
nic_direction FlowCert.queueSetupGuard
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.queueSetupGuard
kept_path FlowCert.queueClearPath

variable {r : Regs} {ret : Addr}

theorem clearRssControlKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (empty : NicExec.NoBuffers b) (pc : b.cpu.RIP = 0x209fb0)
    (ax : b.cpu.GPR[0] = 0) (cx : b.cpu.GPR[1] = 0) :
    Resume.PlanCost e sig (Kept (NicBar.ControlChecked w e sig)) (4*128) i b (fun _ c =>
      QueueCleared w e b c ∧ NicExec.NoBuffers c ∧
      Frame RunService.CqPage b.cpu.external c.cpu.external) := by
  apply (followControlKept (sig := sig) (i := i) (NicExec.prePostPhase w) he h.toReady empty
    h.dmaBacked (NicExec.Queue.rssClear (x := view b) pc ax cx)
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.queueClearPath (x := view b) pc ax cx)).weaken
  rintro _ c ⟨_,live,next,back,y,done,hc,kept⟩
  have regs : c.cpu.GPR = y.regs := hc.regs
  obtain ⟨f,hf⟩ := done.flags
  refine ⟨⟨live,back,hc.pc.trans done.pc,by rw [regs]; exact done.index,
    by rw [regs]; exact done.regs,⟨f,hc.flags.trans hf⟩,?_,?_,?_⟩,next,?_⟩
  · exact fun j hj => (kept _ (.inl (.inr (queueInput hj)))).trans (done.byte hj)
  · exact (done.mem.stable queueInside).trans (kept.mono fun _ hp => .inl (.inl hp))
  · exact fun p hp => (kept p (.inl (.inr hp.1))).trans (done.mem.frame p hp.2)
  · intro p hp
    refine (kept p (.inr hp)).trans (done.mem.frame p ?_)
    unfold RunService.CqPage Window at hp
    unfold offWords Window
    simp only [BitVec.reduceToNat]
    omega

theorem setupRssControlKept (he : EnvValid c6iMetalLayout e) (h : QueueCleared w e a b)
    (empty : NicExec.NoBuffers b) (sp : b.cpu.GPR[4] = 0x123fdf0)
    (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (Kept (NicBar.ControlChecked w e sig)) 19 i b (fun _ c =>
      QueueEntry w e b c ∧ DmaBacked c.cpu.external ∧
      Frame AdminInput b.cpu.external c.cpu.external ∧
      Frame RunService.CqPage b.cpu.external c.cpu.external) := by
  apply (followControlKept (sig := sig) (i := i) (NicExec.prePostPhase w) he h.live empty h.backed
    (.ofGuard (queueSetupGuard (x := view b) h.pc sp bp))
    (.ofGuard (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.FlowCert.queueSetupGuard (x := view b) h.pc sp bp))).weaken
  rintro _ c ⟨_,live,_,back,y,done,hc,kept⟩
  refine ⟨queueEntry live done hc (kept.mono fun _ hp => .inl (.inl hp)),back,?_,?_⟩
  · intro p hp
    refine (kept p (.inl (.inr hp))).trans ?_
    rw [done.ram]
    apply queueStackFrame
    unfold AdminInput Window at hp
    unfold queueOutside Window
    omega
  · intro p hp
    refine (kept p (.inr hp)).trans ?_
    rw [done.ram]
    apply queueStackFrame
    unfold RunService.CqPage Window at hp
    unfold queueOutside Window
    omega

theorem rssControlKept (rx : SubmitRx w e a b) (he : EnvValid c6iMetalLayout e)
    (empty : NicExec.NoBuffers b) (sp : a.cpu.GPR[4] = 0x123fdf0)
    (bp : a.cpu.GPR[5] = 0x123fe80) (saved : SubmitSaved r ret a.cpu.external) :
    Resume.PlanCost e sig (Kept (NicBar.ControlChecked w e sig)) (4*128+19) i b (fun _ c =>
      StringStep b c ∧ SubmitRss w e r ret b c ∧
      Frame RunService.CqPage b.cpu.external c.cpu.external) := by
  have stack := (rx.regs 4 (by decide) (by decide)).trans sp
  have base := (rx.regs 5 (by decide) (by decide)).trans bp
  have path := clearRssControlKept (sig := sig) (i := i) he rx.ready empty rx.pc rx.ax rx.cx
  refine (pcHistory path).bind (m := 19) ?_
  rintro k d ⟨pre,_,clear,idle,cq⟩
  have ds := (clear.regs 4 (by decide) (by decide)).trans stack
  have db := (clear.regs 5 (by decide) (by decide)).trans base
  apply (pcHistory (setupRssControlKept (sig := sig) (i := k) he clear idle ds db)).weaken
  rintro j c ⟨post,_,call,back,admin,keep⟩
  have span := (pre.trans post).map (Q := Guarded w e sig) fun _ _ _ _ _ g => g.1.1
  have frame : Frame (fun p => Resume.StableByte w p ∧ queueOutside p)
      b.cpu.external c.cpu.external :=
    Frame.trans (clear.stable.mono fun _ hp => hp.1) call.frame
  have tables : Frame BootPT.area b.cpu.external c.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable rx.ready.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold queueOutside Window
    omega
  refine ⟨StringStep.queue span clear call,⟨readyThrough rx.ready call.live span tables back,
    RssZero.frame clear.zero admin,saved.frame ?_,KeepsRegs.trans (clear.regs.mono ?_) call.regs,
    frame,d,clear,call,admin⟩,cq.trans keep⟩
  · intro p hp
    unfold Window at hp
    have stable := Inputs.stable rx.ready.cpu.world (p := p) (.inl (by unfold Workspace; omega))
    exact (frame p ⟨stable,by unfold queueOutside Window; omega⟩).trans (rx.frame p stable)
  · simp

end Kernel.Proofs.Direct.NetRun.Early
