import Kernel.Proofs.NicBarControlSpan
import Kernel.Proofs.QueueBootPostRssPlan
import Kernel.Proofs.NicExecRssReturn
import Kernel.Proofs.EgressRunCqBoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Checked.Ena Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b x : PlatformState} {Q : View → Prop}

theorem controlPlanBothCq {R : View → Prop} (he : EnvValid c6iMetalLayout e)
    (h : Ready w e x)
    (prep : RunService.Preparing e sig b i x) (pc : x.cpu.RIP = 0x20913c)
    (base : (view x).reg 14 = 0xa8000040) (count : memLoad x.cpu.external 0x62a9ea 16 = 0)
    (events : EventState 0 false x) (prog : PC.GuardPath 548 (view x) R)
    (hb : Booted pin w e b) (cq : EgressRun.BootCq e sig b i x) :
    Resume.PlanCost e sig (PC.protect (RxChecked w e sig)) 549 i x
      (fun j y => ((∃ u, R u ∧ y.cpu.RFLAGS = u.flags) ∧
        Posted w e sig b i x j y ∧ y.cpu.GPR[15] = 0x1607000 ∧
        ControlRun 0 false e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) ∧
        EgressRun.BootCq e sig b j y) := by
  have run := Rx.controlBeforeBothCq he h prep pc count events prog hb cq
  refine (run.map (Q := PC.protect (RxChecked w e sig))
    (fun _ _ _ _ _ chk => ⟨.inl chk.1,chk.2⟩)).bind (m := 1) ?_
  rintro k z ⟨⟨⟨u,out,mt⟩,before,r15,history,credits⟩,ring⟩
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
  refine ⟨⟨⟨u,out,result.flags.trans mt.flags⟩,?_,(by rw [result.regs]; exact r15),
    history.trans post,paid.trans credits⟩,ring.bar hb result (by decide) (by decide)⟩
  have after : Frame (fun p => Resume.StableByte w p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p)
      z.cpu.external y.cpu.external := by
    obtain ⟨_,_,_,_,_,_,stable,_,done⟩ := result.last
    exact (stable.mono fun _ hp => hp.1).trans (done.frame.mono fun _ hp => hp.2)
  refine ⟨result.ready,result.pc,?_,before.frame.trans (after.mono fun _ hp => ⟨hp.1,hp.2.1⟩),
    (after.load (n := 16) (Rx.tailAway w h.cpu.world)).trans before.count,running,k,z,before,path,result⟩
  rw [result.regs]
  exact before.keep

theorem controlPlanStringCq (he : EnvValid c6iMetalLayout e)
    (h : Ready w e x) (prep : RunService.Preparing e sig b i x) (pc : x.cpu.RIP = 0x20913c)
    (base : (view x).reg 14 = 0xa8000040) (count : memLoad x.cpu.external 0x62a9ea 16 = 0)
    (events : EventState 0 false x)
    (prog : PC.GuardPath 548 (view x) (LoaderBoundary.KeepsDirection (view x) Q))
    (hb : Booted pin w e b) (cq : EgressRun.BootCq e sig b i x) :
    Resume.PlanCost e sig (PC.protect (RxChecked w e sig)) 549 i x
      (fun j y => (StringStep x y ∧ Posted w e sig b i x j y ∧ y.cpu.GPR[15] = 0x1607000 ∧
        ControlRun 0 false e sig i x j y ∧ y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) ∧
        EgressRun.BootCq e sig b j y) := by
  apply (controlPlanBothCq he h prep pc base count events prog hb cq).weaken
  rintro j y ⟨⟨⟨u,out,flags⟩,post⟩,ring⟩
  exact ⟨⟨⟨post.1.es,(congrArg dfBit flags).trans out.2⟩,post⟩,ring⟩

end Kernel.Proofs.Direct.NicBar

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z a d : PlatformState} {i k t l : Nat} {r : Regs}

theorem postRxPCCq (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (h : NicBar.Ready w e x) (pc : x.cpu.RIP = 0x209134)
    (ok : x.cpu.GPR[0].setWidth 32 ≠ 0) (base : x.cpu.GPR[14] = 0xa8000040)
    (counters : Counters x.cpu.external) (prep : RunService.Preparing e sig b i x)
    (events : NicBar.EventState 0 false x) (tx : EgressRun.BeforeTx e sig b i x)
    (mac : EgressRun.Adopted w e sig b i) (cq : EgressRun.BootCq e sig b i x) :
    Resume.PlanCost e sig (PC.protect (AdminCheck w e sig)) 551 i x
      (fun j y => (StringStep x y ∧ AtLink w e sig b i x j y) ∧ EgressRun.BootCq e sig b j y) := by
  have start := toPostString he hb h pc ok counters prep events tx mac
  refine (start.map (Q := PC.protect (AdminCheck w e sig)) fun _ _ _ _ _ q =>
    ⟨.inr (.inr q.1),q.2⟩).bind (m := 549) ?_
  rintro k z ⟨branch,pre⟩
  have reg : (view z).reg 14 = 0xa8000040 :=
    (pre.advance.regs 14 (by decide) (by decide)).trans base
  have prog := LoaderBoundary.Direction.Checked.NicBar.Rx.fill
    (x := view z) pre.advance.pc pre.counters.rxTail pre.advance.ready.dmaBacked
  have enter := cq.quiet hb (pre.branch.map fun _ _ _ _ _ q => q.1.1)
  have run := NicBar.controlPlanStringCq he pre.advance.ready pre.ready pre.advance.pc reg
    pre.counters.rxTail pre.control.state prog.direction hb enter
  apply (run.map (Q := PC.protect (AdminCheck w e sig)) (fun _ _ _ _ _ q =>
    ⟨q.1.elim Or.inl (fun bar => .inr (.inl bar)),q.2⟩)).weaken
  rintro j y ⟨⟨fields,posted,ring,control,credits⟩,after⟩
  exact ⟨⟨branch.trans fields,pre.link hb base posted ring control credits⟩,after⟩

theorem postAfterRssCq (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b)
    (history : Span e sig (PC.protect (Guarded w e sig)) i x k z)
    (fields : StringStep x z) (done : FlowCert.SubmitResult w e r 0x209134 1 x z)
    (base : r[14] = 0xa8000040) (counters : Counters x.cpu.external)
    (prep : RunService.Preparing e sig b i x) (events : NicBar.EventState 0 false x)
    (tx : EgressRun.BeforeTx e sig b i x) (mac : EgressRun.Adopted w e sig b i)
    (cq : EgressRun.BootCq e sig b i x) :
    Resume.PlanCost e sig (PC.protect (AdminCheck w e sig)) 551 k z
      (fun j y => PostedRss w e sig b r i x j y ∧ EgressRun.BootCq e sig b j y) := by
  have quiet : Span e sig (Quiet w e sig) i x k z := history.map fun _ _ _ _ _ q => q.1.1
  obtain ⟨control,credits⟩ := events.throughQuiet quiet
  have words := counters.frame (done.frame.mono fun _ hp => (counterProtected hb.1 hp).1)
  have traced := history.fold (NicBar.RxHistory w e sig b i x)
    ⟨tx,mac,rfl,fun _ lo hi => by omega⟩
    (fun _ _ _ _ prev edge q => historyGuard prev hb edge q.1)
  have ok : z.cpu.GPR[0].setWidth 32 ≠ 0 := by rw [done.ax]; decide
  apply (postRxPCCq he hb done.ready done.pc ok (done.r14.trans base) words
    (prep.through quiet).1 control.state traced.tx traced.mac (cq.quiet hb quiet)).weaken
  rintro j y ⟨⟨df,post⟩,after⟩
  refine ⟨⟨fields.trans df,control.trans post.control,post.credits.trans credits,
    ⟨post.history.tx,post.history.mac,post.history.flag.trans traced.flag,?_⟩,k,z,history,done,post⟩,after⟩
  intro t lo hi
  rcases Nat.lt_or_ge t k with left | right
  · exact traced.steps t lo left
  · exact post.history.steps t right hi

theorem RssCall.postCq (call : RssCall w e sig b r t a l d)
    (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b) (ready : NicBar.Ready w e x)
    (pc : x.cpu.RIP = 0x20a044) (sp : x.cpu.GPR[4] = 0x123fdf0)
    (kept : Frame (Window 0x123fe70 32) d.cpu.external x.cpu.external)
    (ax : x.cpu.GPR[0].setWidth 32 ≠ 0) (base : r[14] = 0xa8000040)
    (counters : Counters x.cpu.external) (prep : RunService.Preparing e sig b i x)
    (events : NicBar.EventState 0 false x) (tx : EgressRun.BeforeTx e sig b i x)
    (mac : EgressRun.Adopted w e sig b i) (cq : EgressRun.BootCq e sig b i x) :
    Resume.PlanCost e sig (PC.protect (AdminCheck w e sig)) 560 i x
      (fun j y => PostedRss w e sig b r i x j y ∧ EgressRun.BootCq e sig b j y) := by
  obtain ⟨_,_,_,_,_,rss⟩ := call.entry
  have resume := StringStep.submitRssReturn (sig := sig) (i := i) rss he ready pc sp kept (by decide)
  rw [ite_eq_right ax] at resume
  refine (resume.history.map (Q := PC.protect (AdminCheck w e sig))
    (fun _ _ _ _ _ q => ⟨.inr (.inr q.1),q.2⟩)).bind (m := 551) ?_
  rintro k z ⟨path,_,fields,done⟩
  exact postAfterRssCq he hb path fields done base counters prep events tx mac cq

end Kernel.Proofs.Direct.NicExec.Queue
