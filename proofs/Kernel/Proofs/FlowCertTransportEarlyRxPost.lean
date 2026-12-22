import Kernel.Proofs.NicBarControlSpan
import Kernel.Proofs.FlowCertTransportEarlyControl
import Kernel.Proofs.NicBarControlString
import Kernel.Proofs.FlowCertTransportEarlyHost

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
open NicBar NicBar.Rx FlowCert
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z d c a b₀ : PlatformState} {i j k l t u h n : Nat}

variable {Q : View → Prop}

theorem controlBeforeBothKept {R : View → Prop} (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e x)
    (prep : RunService.Preparing e sig b i x) (pc : x.cpu.RIP = 0x20913c)
    (count : NicBar.Rx.tail x.cpu.external 0) (events : EventState 0 false x)
    (prog : GuardPath 548 (view x) R) :
    Resume.PlanCost e sig (Kept (FlowCert.Guarded w e sig)) 548 i x
      (fun j y => (∃ u, R u ∧ Matches u (view y)) ∧
        NicBar.Rx.Prepared w e sig b i x j y ∧ y.cpu.GPR[15] = 0x1607000 ∧
        ControlRun 0 false e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) := by
  have initial : NicBar.Rx.Idle x := ⟨prep.dma,prep.empty,prep.enabled,prep.idle,prep.programmed⟩
  have cert := controlFill (x := view x) pc count h.dmaBacked
  have run := followControlKept (i := i) (sig := sig) (NicBar.Rx.stage w) he h.toReady initial
    h.dmaBacked cert prog
  apply ((pcHistory run).map (Q := Kept (FlowCert.Guarded w e sig))
    (fun _ _ _ _ _ chk => chk.relabel chk.logged.1.1)).weaken
  rintro j y ⟨full,_,out,live,post,back,z,⟨done,r15⟩,mt,mem⟩
  have full := full.map (Q := ControlChecked w e sig) (fun _ _ _ _ _ chk => chk.1)
  have path := full.map (Q := FlowCert.Guarded w e sig) (fun _ _ _ _ _ chk => chk.1)
  have history := events.through (full.map fun _ _ _ _ _ chk => chk.2)
  have idle : NicBar.Rx.Idle y := post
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
  have ready : NicBar.Ready w e y :=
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

theorem controlPlanBothKept {R : View → Prop} (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e x)
    (prep : RunService.Preparing e sig b i x) (pc : x.cpu.RIP = 0x20913c)
    (base : (view x).reg 14 = 0xa8000040) (count : memLoad x.cpu.external 0x62a9ea 16 = 0)
    (events : EventState 0 false x)
    (prog : GuardPath 548 (view x) R) :
    Resume.PlanCost e sig (Kept (RxChecked w e sig)) 549 i x
      (fun j y => (∃ u, R u ∧ y.cpu.RFLAGS = u.flags) ∧
        Posted w e sig b i x j y ∧ y.cpu.GPR[15] = 0x1607000 ∧
        ControlRun 0 false e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) := by
  have run := controlBeforeBothKept he h prep pc count events prog
  refine (run.map (Q := Kept (RxChecked w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inl chk.logged.1))).bind (m := 1) ?_
  rintro k z ⟨⟨u,out,mt⟩,before,r15,history,credits⟩
  have reg : (view z).reg 14 = 0xa8000040 :=
    (before.keep 14 (by decide) (by decide)).trans base
  have word : ((view z).reg 0).setWidth 32 = 32 := by
    change z.cpu.GPR[0].setWidth 32 = _
    rw [before.word]; rfl
  have p := ip2091b5.plan (sig := sig) (i := k) he before.ready before.pc reg
  have send := Bar.protectCost p before.ready.cpu.world before.ready.cpu.free
    (fun eq => ip2091b5.notExec (before.pc.symm.trans eq))
    (fun eq => Bar.firstNotRx ip2091b5 (before.pc.symm.trans eq))
  apply ((pcHistory send).map (Q := Kept (RxChecked w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inr chk.logged.1))).weaken
  rintro j y ⟨checked,_,result⟩
  have path := checked.map (Q := NicBar.Checked w e sig) (fun _ _ _ _ _ chk => chk.1)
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

theorem controlPlanStringKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e x)
    (prep : RunService.Preparing e sig b i x) (pc : x.cpu.RIP = 0x20913c)
    (base : (view x).reg 14 = 0xa8000040) (count : memLoad x.cpu.external 0x62a9ea 16 = 0)
    (events : EventState 0 false x)
    (prog : GuardPath 548 (view x) (LoaderBoundary.KeepsDirection (view x) Q)) :
    Resume.PlanCost e sig (Kept (RxChecked w e sig)) 549 i x
      (fun j y => StringStep x y ∧ Posted w e sig b i x j y ∧ y.cpu.GPR[15] = 0x1607000 ∧
        ControlRun 0 false e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) := by
  apply (controlPlanBothKept he h prep pc base count events prog).weaken
  rintro j y ⟨⟨u,out,flags⟩,post⟩
  exact ⟨⟨post.1.es,(congrArg dfBit flags).trans out.2⟩,post⟩

end Kernel.Proofs.Direct.NetRun.Early
