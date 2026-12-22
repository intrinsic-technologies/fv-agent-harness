import Kernel.Proofs.NicExecHost
import Kernel.Proofs.NicAdminAttributePlan
import Kernel.Proofs.NicBarAenqHead
import Kernel.Proofs.RunMacCuts
import Kernel.Proofs.ColdGuardPagingNicWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Attr
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {model a b c d : PlatformState} {l i j k : Nat}

structure HostCall (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  cursor : RunMac.Cursor w e sig model j c
  ready : NicBar.Ready w e c
  cold : DmaCold.Ready c
  admin : NicBar.AdminRegs c.nic.cfg c.cpu.external
  events : NicBar.AenqRegs c.nic.cfg c.cpu.external
  saved : Saved b.cpu.GPR c.cpu.external
  strings : StringStep b c
  zero : FlowCert.initialized 7 c.cpu.external
  history : ∃ k d, Configured w e sig model b k d ∧ FlowCert.HostEntry w e d c ∧
    FlowCert.EarlySpan w e sig k d j c ∧ Span e sig Silent k d j c

theorem Configured.hostSaved (h : Configured w e sig model b k d)
    (entry : FlowCert.HostEntry w e d c) : Saved b.cpu.GPR c.cpu.external := by
  obtain ⟨_,_,start,bar,_⟩ := h.history
  apply start.saved.frame
  refine Frame.trans ((NicExec.barThrough bar).mono ?_) (entry.frame.mono ?_)
  · intro p hp
    apply NicExec.protectedOfWorkspace h.ready.cpu.world
    unfold Window at hp
    unfold Workspace
    omega
  · intro p hp
    rw [InterruptFrame.inside]
    unfold Window at hp
    unfold FlowCert.hostOutside Window
    omega

theorem Configured.hostPages (h : Configured w e sig model b k d)
    (entry : FlowCert.HostEntry w e d c) : FlowCert.initialized 7 c.cpu.external := by
  obtain ⟨_,_,start,_,bar⟩ := h.history
  intro p hp
  refine (entry.queuePages p hp).trans ((bar.aenqDma p ?_).trans (start.pages p ?_))
  · change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
    unfold Window at hp
    omega
  · unfold Window at *
    omega

theorem hostPlan (he : EnvValid c6iMetalLayout e) (cur : RunMac.Cursor w e sig model i b)
    (init : NicExec.AdminStart w e sig l a i b) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) 221 i b (HostCall w e sig model b) := by
  refine (setup he cur init).bind (m := 208) ?_
  intro k d cfg
  have plan := FlowCert.hostCursor he cfg.ready cfg.cold cfg.pc cfg.sp cfg.bp cfg.cursor
  apply (plan.map (Q := PC.protect (ReadCheck w e sig))
    (fun _ _ _ _ _ q => ⟨.inr (.inl q.1),q.2⟩)).weaken
  rintro j c ⟨next,fields,entry,ready,early,silent⟩
  obtain ⟨admin,events⟩ := early.registers cfg.admin cfg.events
  exact ⟨next,ready,entry.ready,admin,events,cfg.hostSaved entry,cfg.strings.trans fields,
    cfg.hostPages entry,k,d,cfg,entry,early,silent⟩

theorem HostCall.frame (h : HostCall w e sig model b j c) :
    Frame (fun p => Protected w p ∧ ¬ Window 0x123fd50 0x138 p)
      b.cpu.external c.cpu.external := by
  obtain ⟨_,_,cfg,entry,_,_⟩ := h.history
  obtain ⟨_,_,start,bar,_⟩ := cfg.history
  refine Frame.trans (start.stable.mono ?_)
    (((NicExec.barThrough bar).mono fun _ hp => hp.1).trans (entry.stable.mono ?_))
  · intro p hp
    refine ⟨hp.1.1,?_⟩
    have off := hp.2
    unfold Window at *
    omega
  · intro p hp
    refine ⟨hp.1.1,?_⟩
    have off := hp.2
    unfold Window at *
    omega

theorem HostCall.ingress (h : HostCall w e sig model b j c) (hb : Booted pin w e model) :
    NicExec.BeforePost e sig model j c ∧ RunService.ClearCq c.cpu.external := by
  have prior := h.cursor.beforePosts hb
  have index := (prior.ticks hb (Nat.le_refl j)).1
  rw [h.cursor.state] at index
  refine ⟨⟨⟨⟨h.cursor.state,index,h.ready.dma,h.cold.armed⟩,prior,?_,?_,?_⟩,
    h.admin,h.events,?_,?_,?_⟩,?_⟩
  · rw [h.cold.dev]; rfl
  · rw [h.cold.dev]; rfl
  · rw [h.cold.dev]; rfl
  · rw [h.cold.dev]; rfl
  · rw [h.cold.dev]; rfl
  · rw [h.cold.dev]; rfl
  · intro p hp
    apply h.zero
    unfold RunService.CqPage Window at hp
    unfold Window
    omega

theorem HostCall.tail (h : HostCall w e sig model b j c) :
    memLoad c.cpu.external 0x62a9e0 16 = memLoad b.cpu.external 0x62a9e0 16 := by
  apply h.frame.load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  refine ⟨NicExec.protectedOfWorkspace h.ready.cpu.world ?_,?_⟩
  · unfold Workspace
    omega
  · unfold Window
    omega

theorem HostCall.words (h : HostCall w e sig model b j c)
    {r : Regs} (prior : BootPair.ResetWords r b.cpu.external) :
    BootPair.ResetWords r c.cpu.external := by
  apply prior.frame
  refine h.frame.mono fun p hp =>
    ⟨NicExec.protectedOfWorkspace h.ready.cpu.world (BootPair.ResetWords.workspace hp),?_⟩
  unfold BootPair.ResetWords.area Window at hp
  unfold Window
  omega

end Kernel.Proofs.Direct.NicAdmin.Attr
