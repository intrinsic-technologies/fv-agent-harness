import Kernel.Proofs.NicBarControlCursorPC
import Kernel.Proofs.ColdGuardPagingNicPC
import Kernel.Proofs.NicBarRxPlan
import Kernel.Proofs.NicBarControlSpan
import Kernel.Proofs.NicBarControlFill

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Ena Kernel.Proofs.Registry
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b x y : PlatformState} {o : StepObs}

namespace Rx

open FlowCert

theorem controlBeforeBoth {R : View → Prop} (he : EnvValid c6iMetalLayout e) (h : Ready w e x)
    (prep : RunService.Preparing e sig b i x) (pc : x.cpu.RIP = 0x20913c)
    (count : tail x.cpu.external 0) (events : EventState 0 false x)
    (prog : PC.GuardPath 548 (view x) R) :
    Resume.PlanCost e sig (PC.protect (FlowCert.Guarded w e sig)) 548 i x
      (fun j y => (∃ u, R u ∧ Matches u (view y)) ∧
        Prepared w e sig b i x j y ∧ y.cpu.GPR[15] = 0x1607000 ∧
        ControlRun 0 false e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) := by
  have initial : Idle x := ⟨prep.dma,prep.empty,prep.enabled,prep.idle,prep.programmed⟩
  have cert := controlFill (x := view x) pc count h.dmaBacked
  have run := followControlBoth (i := i) (sig := sig) (stage w) he h.toReady initial
    h.dmaBacked cert prog
  apply (run.history.map (Q := PC.protect (FlowCert.Guarded w e sig))
    (fun _ _ _ _ _ chk => ⟨chk.1.1,chk.2⟩)).weaken
  rintro j y ⟨full,_,out,live,post,back,z,⟨done,r15⟩,mt,mem⟩
  have full := full.map (Q := ControlChecked w e sig) (fun _ _ _ _ _ chk => chk.1)
  have path := full.map (Q := FlowCert.Guarded w e sig) (fun _ _ _ _ _ chk => chk.1)
  have history := events.through (full.map fun _ _ _ _ _ chk => chk.2)
  have idle : Idle y := post
  have traced : Span e sig (FlowCert.Tracked w e sig) i x j y :=
    path.map fun _ _ _ _ _ chk => chk.1
  obtain ⟨sched,root⟩ := scheduled prep.toScheduled traced
  have tables : Frame BootPT.area x.cpu.external y.cpu.external := by
    refine Frame.trans (done.frame.mono ?_) (mt.mem.mono fun _ hp => Direct.Inputs.tables hp)
    intro p hp
    unfold BootPT.area at hp
    change (¬ (0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000)) ∧ ¬ Window 0x62a9ea 2 p
    unfold Window
    omega
  have ready : Ready w e y :=
    ⟨live,root.trans h.root,h.boot.frame tables,h.slots.frame tables,
      h.backed.through h.cpu.world traced (fun _ _ _ _ chk => chk.live),back⟩
  have cq : Frame RunService.CqPage x.cpu.external y.cpu.external := by
    refine Frame.trans (done.frame.mono ?_) (mem.mono ?_)
    · intro p hp
      unfold RunService.CqPage Window at hp
      change (¬ (0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000)) ∧ ¬ Window 0x62a9ea 2 p
      unfold Window
      omega
    · intro p hp
      right
      unfold RunService.CqPage Window at hp
      unfold Window
      omega
  have ring : Frame RxRing z.ram y.cpu.external := by
    apply mem.mono
    intro p hp
    right
    change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at hp
    unfold Window
    omega
  have regs : y.cpu.GPR = z.regs := mt.regs
  refine ⟨out,?_,(by rw [regs]; exact r15),history⟩
  refine ⟨ready,⟨sched,idle.enabled,idle.empty,prep.zero.frame cq,idle.programmed,idle.idle⟩,
    mt.pc.trans done.pc,?_,?_,?_,done.entries.frame ring,?_,path⟩
  · rw [regs]; exact done.word
  · exact (mt.mem.load (n := 16) tailInput).trans done.count
  · rw [regs]; exact done.keep
  · exact (done.frame.mono fun _ hp =>
      ⟨fun inside => hp.2.1 (.inl inside.dma),hp.2.2⟩).trans
      (mem.mono fun _ hp => .inl hp.1)

theorem postedPC (a : RunService.Preparing e sig b i x)
    (word : ((view x).reg 0).setWidth 32 = 32) (entries : RxEntries x.cpu.external 32)
    (result : Result w e sig 0x2091bc Reg.rxSqDb (.reg 0) i x j y) :
    ∃ live, RunService.Running e sig b j 0 live y := by
  obtain ⟨l,z,o,rfl,path,mt,_,_,ret⟩ := result.last
  obtain ⟨pre,kept⟩ := a.through (w := w) (path.map fun _ _ _ _ _ irq => irq.quiet)
  obtain ⟨t,issue,rfl,_⟩ := ret.bus
  apply pre.first issue.step _ (entries.frame kept)
  rw [issue.ram,view_raise,(raised_fields (sig l) z).2.2.2.2.1]
  change NicBar.store z.cpu.external Reg.rxSqDb (((view z).reg 0).setWidth 32) = _
  have val : ((view z).reg 0).setWidth 32 = 32 := by rw [View.reg,mt.regs]; exact word
  rw [val]

end Rx

theorem controlPlanBoth {R : View → Prop} (he : EnvValid c6iMetalLayout e) (h : Ready w e x)
    (prep : RunService.Preparing e sig b i x) (pc : x.cpu.RIP = 0x20913c)
    (base : (view x).reg 14 = 0xa8000040) (count : memLoad x.cpu.external 0x62a9ea 16 = 0)
    (events : EventState 0 false x)
    (prog : PC.GuardPath 548 (view x) R) :
    Resume.PlanCost e sig (PC.protect (RxChecked w e sig)) 549 i x
      (fun j y => (∃ u, R u ∧ y.cpu.RFLAGS = u.flags) ∧
        Posted w e sig b i x j y ∧ y.cpu.GPR[15] = 0x1607000 ∧
        ControlRun 0 false e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) := by
  have run := Rx.controlBeforeBoth he h prep pc count events prog
  refine (run.map (Q := PC.protect (RxChecked w e sig))
    (fun _ _ _ _ _ chk => ⟨.inl chk.1,chk.2⟩)).bind (m := 1) ?_
  rintro k z ⟨⟨u,out,mt⟩,before,r15,history,credits⟩
  have reg : (view z).reg 14 = 0xa8000040 :=
    (before.keep 14 (by decide) (by decide)).trans base
  have word : ((view z).reg 0).setWidth 32 = 32 := by
    change z.cpu.GPR[0].setWidth 32 = _
    rw [before.word]; rfl
  have send := ip2091b5.planPC (sig := sig) (i := k) he before.ready before.pc reg
  apply (send.history.map (Q := PC.protect (RxChecked w e sig))
    (fun _ _ _ _ _ chk => ⟨.inr chk.1,chk.2⟩)).weaken
  rintro j y ⟨checked,_,result⟩
  have path := checked.map (Q := Checked w e sig) (fun _ _ _ _ _ chk => chk.1)
  have running := Rx.postedPC before.prep word before.entries result
  obtain ⟨post,paid⟩ := result.rxControl history.state before.prep word before.entries
  refine ⟨⟨u,out,result.flags.trans mt.flags⟩,?_,(by rw [result.regs]; exact r15),
    history.trans post,paid.trans credits⟩
  have after : Frame (fun p => Resume.StableByte w p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
      z.cpu.external y.cpu.external := by
    obtain ⟨_,_,_,_,_,_,stable,_,done⟩ := result.last
    exact (stable.mono fun _ hp => hp.1).trans (done.frame.mono fun _ hp => hp.2)
  refine ⟨result.ready,result.pc,?_,before.frame.trans (after.mono fun _ hp => ⟨hp.1,hp.2.1⟩),
    (after.load (n := 16) (Rx.tailAway w h.cpu.world)).trans before.count,running,k,z,before,path,result⟩
  rw [result.regs]
  exact before.keep

end Kernel.Proofs.Direct.NicBar
