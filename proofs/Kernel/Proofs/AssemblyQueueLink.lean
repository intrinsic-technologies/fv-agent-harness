import Kernel.Proofs.AssemblyBootRssInputs
import Kernel.Proofs.AssemblyQueueBranch
import Kernel.Proofs.AssemblyQueueDisable
import Kernel.Proofs.AssemblyQueueScan
import Kernel.Proofs.QueueBootLinkWordsDisable
import Kernel.Proofs.QueueBootLinkScan
import Kernel.Proofs.AssemblyQueuePublish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkRoute
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open NicExec.Queue (AtCaller PostedRss)
open RunService (LinkScanCheck)
open Kernel.Proofs.Direct.EgressRun (BootCq AdminCq TxIndices)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure TxSpans (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Prop where
  poll : ∀ {r i x k z start}, PostedRss w e sig b r i x k z →
    r[5] = 0x123ffd0 → NanoTime.mhz x.cpu.external ≠ 0 →
    x.nic.dev.ctrl.groups ≠ 0 → x.nic.dev.ctrl.credits = 16 →
    EgressRun.BeforeTx e sig b i x →
    EventHistory (traceWith e sig b) (obsWith e sig b) start i →
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k z
      (fun j y => LinkPoll.AfterRss w e sig b start x k z j y ∧ Span e sig (LinkScanCheck e sig) k z j y)
  drain : ∀ {start d h up i x}, LinkDrain.Begin w e sig b start d h up i x →
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (fun j y => LinkDrain.Checked w e sig b start d i x j y ∧ Span e sig (LinkScanCheck e sig) i x j y)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {start d h i j k t : Nat} {up : Bool} {r regs : Regs}

theorem TxState.pass (init : TxState e sig b i x) (hb : Booted pin w e b)
    (scan : LinkPoll.Pass w e sig b i x j y)
    (span : Span e sig (LinkScanCheck e sig) i x j y) : TxState e sig b j y := by
  have seat := scan.txSeat hb.1 init.seat
  exact ⟨init.ring.pass hb scan span,seat⟩

theorem txSpans (hb : Booted pin w e b) : TxSpans w e sig b where
  poll := LinkPoll.afterRssQ hb.2.1 hb
  drain := LinkDrain.planQ hb.2.1

theorem finishTx (scans : TxSpans w e sig b) (init : TxState e sig b i x)
    (hb : Booted pin w e b) (pre : LinkDrain.Begin w e sig b start d h up i x)
    (tx : EgressRun.BeforeTx e sig b i x) (queues : LinkDrain.Queues x)
    (mac : EgressRun.Adopted w e sig b i) (zero : FlagZero (traceWith e sig b) i)
    (sp : x.cpu.GPR[4] = 0x123fe90) (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (regs : AdminRegs x.nic.cfg x.cpu.external) (marks : DmaRun.Markers x.cpu.external) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) i x (TxEnd w e sig b r i x) := by
  apply (LinkPoll.ticks b (scans.drain pre)).bind
  rintro k z ⟨⟨out,kept⟩,path⟩
  obtain ⟨hist,off⟩ := out.history hb tx mac zero path
  have seg := Segment.pass out.toPass path
  have covered := init.ring.scanInputs hb pre.rx.active out.toPass kept
  have stk := (out.keep 4 (by decide) (by decide)).trans sp
  have tail : (memLoad z.cpu.external 0x62a9e0 16).toNat ≤ 11 := by rw [out.tail]; exact bound
  have rx := out.rx pre.rx
  rcases out.result with failure | ⟨ok,_⟩
  · apply (offlineTx hb out.ready rx hist.tx off failure stk
      (by rw [out.frequency]; exact nz) (out.caller saved) tail).weaken
    exact fun done => TxEnd.prepend seg covered done
  obtain ⟨q,t,l,sample⟩ := out.sample hb pre.rx tx queues ok
  apply (sample.publish hb out.ready.toReady ok hist.mac off).plan.bind
  intro n a online
  obtain ⟨sp',saved',bound'⟩ := online.caller stk (out.caller saved) tail
  have live := published hb rx (keepIdle pre.settled.state.idle out.same) (out.admin regs)
    (marks.frame (LinkDisable.acq out.mem)) online
  have pub : Segment w e sig k z n a :=
    ⟨online.path.map (fun _ _ _ _ _ hit => ⟨.inr hit.1,hit.2⟩),online.fields,
      DmaRun.publish_frame online.out⟩
  have groups := (pre.disabled.since i pre.disabled.lt (Nat.le_refl _)).2
  rw [tx.state] at groups
  have idle : RunService.QuietDevice z.nic.dev :=
    ⟨keepIdle pre.settled.state.idle out.same,
      (congrArg (fun r => r.ctrl.groups) out.same).trans groups⟩
  have after := (init.pass hb out.toPass kept).publication hb idle online
  have checks := rx.active.bootFlag hb hist.tx (online.path.map fun _ _ _ _ _ q => q.1)
  apply (onlineJumpTx after hb live online.status online.out.ready online.out.rip sp' saved' bound').plan.weaken
  intro _ _ done
  exact TxEnd.prepend (seg.trans pub) (covered.trans checks) done

theorem commandTx (scans : TxSpans w e sig b) (edges : LinkDisable.QueueEdges w e sig b)
    (carry : AdminCq w e sig b) (init : TxState e sig b i x)
    (hb : Booted pin w e b) (pre : LinkDisable.Start w e sig b start h up i x)
    (req : LinkDisable.Request x.nic.dev) (admin : AdminRegs x.nic.cfg x.cpu.external)
    (events : AenqRegs x.nic.cfg x.cpu.external) (clear : NicAdmin.Submit.ClearFrom 10 x.cpu.external)
    (saved : NicExec.Saved r x.cpu.external) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) i x (TxEnd w e sig b r i x) := by
  apply (LinkDisable.enterSeat hb pre init.seat).plan.bind
  rintro k a ⟨cmd,seat⟩
  have atCommand := cmd.cq hb init.ring
  apply (cmd.runTx edges carry atCommand hb (req.keep cmd.control.same) (cmd.control.admin admin)
    (cmd.control.aenq events) (clear.frame (LinkDisable.acq cmd.control.mem))).bind
  rintro l c ⟨ret,after,same,issued⟩
  apply (ret.branchTx cmd hb).plan.bind
  rintro n z ⟨next,stable⟩
  obtain ⟨body,stack⟩ := commandFrame ret
  have entryChecks := pre.rx.active.bootQuiet hb pre.tx (cmd.caller.path.map fun _ _ _ _ _ q => q.1.1)
  have retChecks := ret.rx.active.bootQuiet hb ret.history.tx next.part.path
  have checks := (entryChecks.trans issued).trans retChecks
  have full := ((Segment.caller cmd.caller).trans body).trans (Segment.part next.part next.path)
  have saved' := saved.frame ((cmd.caller.controls hb.1).mono fun _ => Or.inl)
  have keep : Frame (Window 0x123ffa8 56) c.cpu.external z.cpu.external := by
    apply next.part.frame.mono
    intro p hp
    refine ⟨(NicExec.reportKept hb.1 (.inl hp)).1.1,?_⟩
    unfold Window at hp ⊢
    omega
  have freq : NanoTime.mhz z.cpu.external ≠ 0 := by
    have eq := NanoTime.freq_frame (body.fixed.mono (fun p hp => nic_fixed_below hb.1
      (by unfold inData at hp; omega)))
    rw [next.part.frequency,eq]
    exact cmd.nz
  have bound : (memLoad z.cpu.external 0x62a9e0 16).toNat ≤ 11 := by
    have area : Inside Workspace 0x62a9e0 2 := by direct_guard []
    have tail : memLoad z.cpu.external 0x62a9e0 16 = memLoad c.cpu.external 0x62a9e0 16 := by
      apply next.part.frame.load
      refine ⟨area.1,area.2.1,?_⟩
      intro p lo hi
      refine ⟨Inputs.stable hb.1 (.inl (area.2.2 p lo hi)),?_⟩
      simp only [BitVec.reduceToNat] at lo hi
      unfold Window
      omega
    rw [tail,ret.out.tail]
    decide
  have caller := saved'.frame (stack.trans keep)
  rcases next.outcome with ⟨failed,_⟩ | ⟨d,entry,queues,regs,markers⟩
  · apply (offlineTx hb next.part.ready next.rx next.history.tx next.zero failed next.sp
      freq caller bound).weaken
    exact fun done => TxEnd.prepend full checks done
  have frame : Frame TxIndices c.cpu.external z.cpu.external := by
    apply next.part.frame.mono
    intro p hp
    refine ⟨Inputs.stable hb.1 (txInput hp),?_⟩
    unfold TxIndices Window at hp
    unfold Window
    omega
  have state : TxState e sig b n z :=
    ⟨after.quiet hb next.part.path,seat.transport ((stable entry.pc).trans same)
      (ret.txFrame.trans frame)⟩
  apply (finishTx scans state hb entry next.history.tx queues next.history.mac next.zero next.sp caller bound
    freq regs markers).weaken
  exact fun done => TxEnd.prepend full checks done

theorem afterRssTx (scans : TxSpans w e sig b) (edges : LinkDisable.QueueEdges w e sig b)
    (carry : AdminCq w e sig b) (init : TxState e sig b k z)
    (hb : Booted pin w e b) (pre : AtCaller w e sig b t regs 10 i x)
    (post : PostedRss w e sig b r i x k z)
    (path : Span e sig (PC.protect (NicExec.AdminCheck w e sig)) i x k z)
    (bp : r[5] = 0x123ffd0) (nz : NanoTime.mhz x.cpu.external ≠ 0)
    (zero : FlagZero (traceWith e sig b) i)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start i)
    (clear : NicAdmin.Submit.ClearFrom 10 x.cpu.external)
    (credits : x.nic.dev.ctrl.credits = 16) (groups : x.nic.dev.ctrl.groups ≠ 0)
    (req : LinkDisable.Request x.nic.dev)
    (checks : Span e sig (RunIngress.BootCheck e sig) i x k z) :
    Resume.Plan e sig (PC.protect (Assembly.Tick w e sig b)) k z (TxEnd w e sig b regs i x) := by
  obtain ⟨first,off,saved,tail⟩ := posted hb pre post path zero
  have poll := scans.poll post bp nz groups credits pre.tx history
  apply (LinkPoll.ticks b poll).bind
  rintro j y ⟨⟨out,kept⟩,scan⟩
  have seg := first.trans (Segment.pass out.toExit.toPass scan)
  have covered := checks.trans (init.ring.scanInputs hb post.active out.toExit.toPass kept)
  obtain ⟨hist,flag⟩ := out.history hb post.history.tx post.history.mac off scan
  have count : memLoad y.cpu.external 0x62a9e0 16 = 10 := out.tail.trans tail
  have freq : NanoTime.mhz y.cpu.external ≠ 0 := by rw [out.frequency,post.frequency]; exact nz
  rcases out.result with failed | ⟨ip,q,level,bound,bx,paid⟩
  · apply (offlineTx hb out.ready out.posted hist.tx flag failed out.sp freq
      (out.caller saved) (by rw [count]; decide)).weaken
    exact fun done => TxEnd.prepend seg covered done
  have entry : LinkDisable.Start w e sig b start q level j y :=
    ⟨out.ready,ip,out.sp,out.bp,out.bar,out.base,bx,bound,count,freq,out.posted,
      hist.tx,hist.mac,flag,paid⟩
  have mem := post.control.mem.trans out.mem
  apply (commandTx scans edges carry (init.pass hb out.toExit.toPass kept)
    hb entry (req.keep (out.same.trans post.control.same))
    (out.admin (post.control.admin pre.admin)) (out.aenq (post.control.aenq pre.aenq))
    (clear.frame (LinkDisable.acq mem)) (out.caller saved)).weaken
  exact fun done => TxEnd.prepend seg covered done

end Kernel.Proofs.Direct.NicBar.LinkRoute
