import Kernel.Proofs.RunGuardAdminCount
import Kernel.Proofs.NicBarLinkDevice
import Kernel.Proofs.NicExecQueueContext

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkRoute
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open NicExec.Queue (AtCaller PostedRss)
open NetRun (AdminCount)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a x y z : PlatformState} {start d h i j k t : Nat} {up : Bool} {r regs : Regs}

theorem downCount {v : BitVec 32} (out : NicExec.AtReport w e sig b x r false v j y) :
    AdminCount y := by
  have off := out.status.published.1
  rw [out.before.state] at off
  exact AdminCount.offline off

theorem offlineCount (hb : Booted pin w e b) (ready : Ready w e x)
    (rx : RunService.BootRx e sig b i x) (tx : EgressRun.BeforeTx e sig b i x)
    (zero : FlagZero (traceWith e sig b) i) (pc : x.cpu.RIP = 0x208ed0)
    (sp : x.cpu.GPR[4] = 0x123fe90) (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) i x
      (fun l v => End w e sig b r i x l v ∧ AdminCount v) := by
  have flag := zero i (Nat.le_refl _)
  rw [tx.state] at flag
  have down : memLoad x.cpu.external 0x62a9d8 32 = 0 :=
    (NicExec.flagLoad _).trans (congrArg UInt32.toBitVec flag)
  have route := NicExec.reportOfflineTrace hb.2.1 hb tx ready pc sp down nz saved bound
  have proof := BootPair.planPairedWith (w := w)
    (H := Span e sig (PC.protect (NicExec.ShutdownStep w e sig)) i x)
    route (.zero _ _) (fun edge chk prior =>
      ⟨(Assembly.Tick.nicShutdown (b := b) chk.1).replay,prior.snoc edge chk⟩)
  apply (proof.map (Q := PC.protect (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ chk => ⟨.nicShutdown chk.1.1,chk.1.2⟩)).weaken
  rintro j y ⟨⟨str,out,reset,_⟩,path⟩
  refine ⟨?_,downCount out⟩
  exact ⟨⟨path.map (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩),str,out.frame⟩,
    false,x,_,out,.offline (DmaRun.unused_reset (rx.active.scheduled.through path) out.before reset)⟩

theorem reportUpCount (hb : Booted pin w e b) (pre : DmaRun.ReadyBoot e sig b i x)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i true)
    (live : Live.Ready w e x) (pc : x.cpu.RIP = 0x208ed0) (sp : x.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved r x.cpu.external)
    (eleven : memLoad x.cpu.external 0x62a9e0 16 = 11) :
    Resume.PlanCost e sig (PC.protect (Assembly.Tick w e sig b)) 5 i x
      (fun l v => End w e sig b r i x l v ∧ AdminCount v) := by
  have raised := status.published.1
  rw [pre.tx.state] at raised
  have up : memLoad x.cpu.external 0x62a9d8 32 ≠ 0 := by
    rw [NicExec.flagLoad,raised]
    decide
  have cert := LoaderBoundary.Direction.Checked.NicExec.reportUp (x := view x) pc sp up
  have route := NicExec.reportPlanPC (i := i) (sig := sig) hb.2.1 live cert
  apply (route.history.map (Q := PC.protect (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ q => ⟨.nicGuarded q.1,q.2⟩)).weaken
  rintro j y ⟨path,_,fields,entry⟩
  have calls : Span e sig (NicExec.Guarded w e sig) i x j y := path.map fun _ _ _ _ _ q => q.1
  have active := status.through pre.tx.state pre.tx.cover live.dma calls
    (fun _ _ _ _ _ q => Console.quiet_bar q.1) entry.flag
  have out := entry.finish (b := x) hb pre.tx calls active saved (by rw [eleven]; decide) (.refl _)
  refine ⟨?_,fun _ => entry.count.trans eleven⟩
  refine ⟨⟨path.map (fun _ _ _ _ _ q => ⟨.guarded q.1,q.2⟩),fields,out.frame⟩,
    true,x,5,out,.online (pre.quiet hb (calls.map fun _ _ _ _ _ q => q.1) (entry.frame.mono ?_))⟩
  intro p hp
  refine ⟨Inputs.stable hb.1 (RunService.counter_input hp),?_⟩
  unfold RunService.CounterBytes Window at hp
  unfold NicExec.ReportOutside Window
  omega

theorem onlineJumpCount (hb : Booted pin w e b) (pre : DmaRun.ReadyBoot e sig b i x)
    (status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i true)
    (live : Live.Ready w e x) (pc : x.cpu.RIP = 0x209411) (sp : x.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved r x.cpu.external)
    (eleven : memLoad x.cpu.external 0x62a9e0 16 = 11) :
    Resume.PlanCost e sig (PC.protect (Assembly.Tick w e sig b)) 6 i x
      (fun l v => End w e sig b r i x l v ∧ AdminCount v) := by
  have jump := NicExec.onlineBranch (sig := sig) (i := i) hb.2.1 live pc
  refine (jump.history.map (Q := PC.protect (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ q => ⟨.nicGuarded q.1,q.2⟩)).bind (m := 5) ?_
  rintro k a ⟨path,_,str,ready,ip,regs,fr⟩
  obtain ⟨next,ok⟩ := pre.guarded hb status (path.map fun _ _ _ _ _ q => q.1) fr
  have stack := saved.frame (fr.mono fun _ hp => (NicExec.reportKept hb.1 (.inl hp)).1.1)
  have data : Frame Console.Report.NicFields x.cpu.external a.cpu.external :=
    fr.mono fun p hp => (Console.Report.fieldsStable hb.1 p hp).1
  have count : memLoad a.cpu.external 0x62a9e0 16 = memLoad x.cpu.external 0x62a9e0 16 :=
    data.load (n := 16) (Console.Report.fieldsArea.sub 26 2 (by decide))
  apply (reportUpCount hb next ok ready ip (by rw [regs,sp]) stack (count.trans eleven)).weaken
  rintro j y ⟨out,admin⟩
  exact ⟨End.prepend ⟨path.map (fun _ _ _ _ _ q => ⟨.guarded q.1,q.2⟩),str,
    fr.mono fun _ hp => hp.1⟩ out,admin⟩

theorem publishCount (online : LinkDrain.Online w e sig b i x j y) :
    memLoad y.cpu.external 0x62a9e0 16 = memLoad x.cpu.external 0x62a9e0 16 := by
  have fr : Frame (fun p => Resume.StableByte w p ∧ ¬ Window 0x62a9d8 4 p)
      x.cpu.external y.cpu.external :=
    ((NicExec.flagKeep x.cpu.external 1).mono fun _ hp => hp.2).trans
      (online.out.stable.mono fun _ hp => hp.1)
  apply fr.load
  refine ⟨by decide,by decide,?_⟩
  intro p lo hi
  simp only [BitVec.reduceToNat] at lo hi
  have field : Console.Report.NicFields p := by unfold Console.Report.NicFields Window; omega
  refine ⟨(Console.Report.fieldsStable online.out.ready.cpu.world _ field).1,?_⟩
  unfold Window
  omega

theorem finishCount (hb : Booted pin w e b) (pre : LinkDrain.Begin w e sig b start d h up i x)
    (tx : EgressRun.BeforeTx e sig b i x) (queues : LinkDrain.Queues x)
    (mac : EgressRun.Adopted w e sig b i) (zero : FlagZero (traceWith e sig b) i)
    (sp : x.cpu.GPR[4] = 0x123fe90) (saved : NicExec.Saved r x.cpu.external)
    (eleven : memLoad x.cpu.external 0x62a9e0 16 = 11)
    (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (regs : AdminRegs x.nic.cfg x.cpu.external) (marks : DmaRun.Markers x.cpu.external) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) i x
      (fun l v => End w e sig b r i x l v ∧ AdminCount v) := by
  apply (LinkPoll.ticks b (LinkDrain.plan hb.2.1 pre)).bind
  rintro k z ⟨out,path⟩
  obtain ⟨hist,off⟩ := out.history hb tx mac zero path
  have seg := Segment.pass out.toPass path
  have stk := (out.keep 4 (by decide) (by decide)).trans sp
  have tail : (memLoad z.cpu.external 0x62a9e0 16).toNat ≤ 11 := by rw [out.tail,eleven]; decide
  have rx := out.rx pre.rx
  rcases out.result with failure | ⟨ok,_⟩
  · apply (offlineCount hb out.ready rx hist.tx off failure stk
      (by rw [out.frequency]; exact nz) (out.caller saved) tail).weaken
    exact fun done => ⟨End.prepend seg done.1,done.2⟩
  obtain ⟨q,t,l,sample⟩ := out.sample hb pre.rx tx queues ok
  apply (sample.publish hb out.ready.toReady ok hist.mac off).plan.bind
  intro n a online
  obtain ⟨sp',saved',_⟩ := online.caller stk (out.caller saved) tail
  have live := published hb rx (keepIdle pre.settled.state.idle out.same) (out.admin regs)
    (marks.frame (LinkDisable.acq out.mem)) online
  have pub : Segment w e sig k z n a :=
    ⟨online.path.map (fun _ _ _ _ _ hit => ⟨.inr hit.1,hit.2⟩),online.fields,
      DmaRun.publish_frame online.out⟩
  have eq := (publishCount online).trans (out.tail.trans eleven)
  apply (onlineJumpCount hb live online.status online.out.ready online.out.rip sp' saved' eq).plan.weaken
  exact fun done => ⟨End.prepend (seg.trans pub) done.1,done.2⟩

end Kernel.Proofs.Direct.NicBar.LinkRoute
