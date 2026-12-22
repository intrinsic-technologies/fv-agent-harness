import Kernel.Proofs.QueueBootAdminFrame
import Kernel.Proofs.FlowCertAdminBar
import Kernel.Proofs.NicExecQueueTicks
import Kernel.Proofs.AssemblyQueueCommand
import Kernel.Proofs.EgressRunCqPrepare
import Kernel.Proofs.EgressRunStartup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.RssCq
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def rssCqPhase (w : InitialWorld) : FlowCert.Phase w where
  pre x := NoBuffers x ∧ EgressRun.Unposted x.nic.dev
  kept p := (prePostPhase w).kept p ∨ EgressRun.CqBytes p
  scratch := by
    rintro p (kept | cq)
    · exact (prePostPhase w).scratch p kept
    · rw [InterruptFrame.inside]
      unfold EgressRun.CqBytes Window at cq
      omega
  raise := by
    intro x h s
    exact ⟨(prePostPhase w).raise h.1 s,by rw [(raised_fields s x).1]; exact h.2⟩
  tick := by
    intro e x t y o prior bus svc bar
    obtain ⟨post,frame⟩ := (prePostPhase w).tick prior.1 bus svc bar
    obtain ⟨u,hu,rfl,rfl⟩ := retired_iff.mp svc.exactStep
    have eq := RunSecurity.bus_unique hu bus
    subst u
    have silent : Kernel.Proofs.Checked.Ena.barEvents x.nic.cfg t.external.ram = [] := svc.quiet.2.2
    obtain ⟨up,cq⟩ := EgressRun.RssCq.cqTick (a := x) (t := t) e prior.1 prior.2 silent bar
    exact ⟨⟨post,up⟩,fun p hp => hp.elim (frame p) (cq p)⟩

end Kernel.Proofs.Direct.NicExec.RssCq

namespace Kernel.Proofs.Direct.FlowCert.RssCq
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {a b c : PlatformState} {i j : Nat} {r : Regs} {ret : Addr}

theorem clearRssControlCq (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pre : NicExec.NoBuffers b ∧ EgressRun.Unposted b.nic.dev) (pc : b.cpu.RIP = 0x209fb0)
    (ax : b.cpu.GPR[0] = 0) (cx : b.cpu.GPR[1] = 0) :
    Resume.PlanCost e sig (PC.protect (NicBar.ControlChecked w e sig)) (4*128) i b (fun _ c =>
      QueueCleared w e b c ∧ (NicExec.NoBuffers c ∧ EgressRun.Unposted c.nic.dev) ∧
      Frame RunService.CqPage b.cpu.external c.cpu.external ∧
      Frame EgressRun.CqBytes b.cpu.external c.cpu.external) := by
  apply (NicBar.followControlPC (sig := sig) (i := i) (NicExec.RssCq.rssCqPhase w) he h.toReady pre
    h.dmaBacked (NicExec.Queue.rssClear (x := view b) pc ax cx)
    (PC.Checked.FlowCert.queueClearPath (x := view b) pc ax cx)).weaken
  rintro _ c ⟨live,next,back,y,done,hc,kept⟩
  have regs : c.cpu.GPR = y.regs := hc.regs
  obtain ⟨f,hf⟩ := done.flags
  refine ⟨⟨live,back,hc.pc.trans done.pc,by rw [regs]; exact done.index,
    by rw [regs]; exact done.regs,⟨f,hc.flags.trans hf⟩,?_,?_,?_⟩,next,?_,?_⟩
  · exact fun j hj => (kept _ (.inl (.inl (.inr (queueInput hj))))).trans (done.byte hj)
  · exact (done.mem.stable queueInside).trans (kept.mono fun _ hp => .inl (.inl (.inl hp)))
  · exact fun p hp => (kept p (.inl (.inl (.inr hp.1)))).trans (done.mem.frame p hp.2)
  · intro p hp
    refine (kept p (.inl (.inr hp))).trans (done.mem.frame p ?_)
    unfold RunService.CqPage Window at hp
    unfold offWords Window
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp
    refine (kept p (.inr hp)).trans (done.mem.frame p ?_)
    unfold EgressRun.CqBytes Window at hp
    unfold offWords Window
    simp only [BitVec.reduceToNat]
    omega

theorem setupRssControlCq (he : EnvValid c6iMetalLayout e) (h : QueueCleared w e a b)
    (pre : NicExec.NoBuffers b ∧ EgressRun.Unposted b.nic.dev) (sp : b.cpu.GPR[4] = 0x123fdf0)
    (bp : b.cpu.GPR[5] = 0x123fe80) :
    Resume.PlanCost e sig (PC.protect (NicBar.ControlChecked w e sig)) 19 i b (fun _ c =>
      QueueEntry w e b c ∧ DmaBacked c.cpu.external ∧
      Frame AdminInput b.cpu.external c.cpu.external ∧
      Frame RunService.CqPage b.cpu.external c.cpu.external ∧
      Frame EgressRun.CqBytes b.cpu.external c.cpu.external) := by
  apply (NicBar.followControlPC (sig := sig) (i := i) (NicExec.RssCq.rssCqPhase w) he h.live pre
    h.backed (.ofGuard (queueSetupGuard (x := view b) h.pc sp bp))
    (.ofGuard (PC.Checked.FlowCert.queueSetupGuard (x := view b) h.pc sp bp))).weaken
  rintro _ c ⟨live,_,back,y,done,hc,kept⟩
  refine ⟨queueEntry live done hc (kept.mono fun _ hp => .inl (.inl (.inl hp))),back,?_,?_,?_⟩
  · intro p hp
    refine (kept p (.inl (.inl (.inr hp)))).trans ?_
    rw [done.ram]
    apply queueStackFrame
    unfold AdminInput Window at hp
    unfold queueOutside Window
    omega
  · intro p hp
    refine (kept p (.inl (.inr hp))).trans ?_
    rw [done.ram]
    apply queueStackFrame
    unfold RunService.CqPage Window at hp
    unfold queueOutside Window
    omega
  · intro p hp
    refine (kept p (.inr hp)).trans ?_
    rw [done.ram]
    apply queueStackFrame
    unfold EgressRun.CqBytes Window at hp
    unfold queueOutside Window
    omega

theorem rssControlCq (rx : SubmitRx w e a b) (he : EnvValid c6iMetalLayout e)
    (empty : NicExec.NoBuffers b) (up : EgressRun.Unposted b.nic.dev)
    (sp : a.cpu.GPR[4] = 0x123fdf0)
    (bp : a.cpu.GPR[5] = 0x123fe80) (saved : SubmitSaved r ret a.cpu.external) :
    Resume.PlanCost e sig (PC.protect (NicBar.ControlChecked w e sig)) (4*128+19) i b (fun _ c =>
      StringStep b c ∧ SubmitRss w e r ret b c ∧
      Frame RunService.CqPage b.cpu.external c.cpu.external ∧
      Frame EgressRun.CqBytes b.cpu.external c.cpu.external) := by
  have stack := (rx.regs 4 (by decide) (by decide)).trans sp
  have base := (rx.regs 5 (by decide) (by decide)).trans bp
  have path := clearRssControlCq (sig := sig) (i := i) he rx.ready ⟨empty,up⟩ rx.pc rx.ax rx.cx
  refine path.history.bind (m := 19) ?_
  rintro k d ⟨pre,_,clear,idle,cq,cqT⟩
  have ds := (clear.regs 4 (by decide) (by decide)).trans stack
  have db := (clear.regs 5 (by decide) (by decide)).trans base
  apply (setupRssControlCq (sig := sig) (i := k) he clear idle ds db).history.weaken
  rintro j c ⟨post,_,call,back,admin,keep,keepT⟩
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
    frame,d,clear,call,admin⟩,cq.trans keep,cqT.trans keepT⟩
  · intro p hp
    unfold Window at hp
    have stable := Inputs.stable rx.ready.cpu.world (p := p) (.inl (by unfold Workspace; omega))
    exact (frame p ⟨stable,by unfold queueOutside Window; omega⟩).trans (rx.frame p stable)
  · simp

end Kernel.Proofs.Direct.FlowCert.RssCq

namespace Kernel.Proofs.Direct.NicExec.Queue.RssCq
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j t : Nat} {r regs : Regs} {m : Ram}

theorem rssWithEventsCq (hb : Booted pin w e b)
    (h : FlowCert.SubmitResume w e FlowCert.rxSqBytes r 0x209134 x)
    (prior : BeforePost e sig b i x) (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 8 0x1044 m) (copy : FlowCert.QueueCopy 8 m x.cpu.external)
    (events : NicBar.EventState 0 false x) (src : EgressRun.BootCq e sig b i x) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 545 i x (fun j y =>
      (RssCall w e sig b r i x j y ∧ NicBar.ControlRun 0 false e sig i x j y ∧
        y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) ∧ EgressRun.BootCq e sig b j y) := by
  have he := hb.2.1
  have start := StringStep.submitRx (i := i) (sig := sig) he h.ready h.pc h.r14 h.bx ax h.reads
    (reply.stack copy (by decide))
  apply (start.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ g => ⟨.inl g.1,g.2⟩)).bind (m := 4*128+19)
  rintro k z ⟨left,_,step,route⟩
  obtain ⟨middle,kept⟩ := prior.guarded (w := w) (left.map fun _ _ _ _ _ p => p.1)
  have zq : EgressRun.BootCq e sig b k z :=
    src.through hb left fun dma s => ⟨s.1.1.noTx,.quiet s.1.1 dma⟩
  have rss := FlowCert.RssCq.rssControlCq (i := k) (sig := sig) route he middle.noBuffers
    zq.tx.idle h.sp h.bp h.saved
  apply (rss.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ g => ⟨.inr (.inl g.1.1),g.2⟩)).weaken
  rintro j y ⟨right,_,finish,entry,frame,frameT⟩
  have path := right.map (Q := PC.protect (FlowCert.Guarded w e sig))
    fun _ _ _ _ _ g => ⟨g.1.1,g.2⟩
  have quiet := (left.map (Q := NicBar.ControlQuiet e sig)
    fun _ _ _ _ _ q => .ofQuiet q.1.1).trans (right.map fun _ _ _ _ _ q => q.1.2)
  have silent : Span e sig EgressRun.QuietTx k z j y :=
    path.map fun _ _ _ _ _ q => by
      unfold EgressRun.QuietTx Tx.txDoorbellWrites
      rw [q.1.1.live.quiet.2.2]
      rfl
  have yq : EgressRun.BootCq e sig b j y := zq.kept (zq.tx.span hb silent) frameT
    (silent.fold (fun t _ => k ≤ t) (Nat.le_refl _) (fun _ _ _ _ lo _ _ => Nat.le_succ_of_le lo))
  refine ⟨⟨⟨step.trans finish,middle.through path ?_,kept.trans frame,k,z,left,route,path,entry⟩,
    events.through quiet⟩,yq⟩
  intro l a c o q
  obtain ⟨u,bus,bar⟩ := q.1.1.retiredBar
  exact .quiet q.1.1.live.quiet.2.2 ⟨_,bus.ram,bar⟩

theorem rssCommandCq (hb : Booted pin w e b) (start : AtCaller w e sig b t regs 9 i x)
    (back : FlowCert.SubmitResume w e FlowCert.rxSqBytes r 0x209134 x)
    (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 8 0x1044 m) (copy : FlowCert.QueueCopy 8 m x.cpu.external)
    (src : EgressRun.BootCq e sig b i x) :
    Resume.PlanCost e sig (Assembly.Tick w e sig b) 545 i x (fun j y =>
      RssEntered w e sig b t regs r i x j y ∧ EgressRun.BootCq e sig b j y) := by
  have path := rssWithEventsCq hb back start.rx ax reply copy start.events src
  apply (path.map (Q := Assembly.Tick w e sig b) (fun _ _ _ _ _ q => .nicRead q.1)).weaken
  rintro j y ⟨⟨out,ctrl,credits⟩,cq⟩
  obtain ⟨post,hist,call⟩ := out.advance hb start ctrl
  exact ⟨⟨call,post,out,hist,ctrl,credits⟩,cq⟩

end Kernel.Proofs.Direct.NicExec.Queue.RssCq
