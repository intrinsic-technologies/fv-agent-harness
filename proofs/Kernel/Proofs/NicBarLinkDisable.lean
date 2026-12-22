import Kernel.Proofs.NicBarLinkHistory
import Kernel.Proofs.NicBarLinkRss
import Kernel.Proofs.FlowCertProtectedPlans
import Kernel.Proofs.NicExecQueueCommand

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDisable
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open NicExec.Queue (CallerSpan callerKept)
open EntryRestore.Handoff (StringStep quietES)
open FlowCert (disableReq disableBytes FeatureEntry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Start (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start h : Nat) (up : Bool) (i : Nat) (x : PlatformState) : Prop where
  ready : Ready w e x
  pc : x.cpu.RIP = 0x2092b0
  sp : x.cpu.GPR[4] = 0x123fe90
  bp : x.cpu.GPR[5] = 0x123ffd0
  bar : x.cpu.GPR[14] = 0xa8000040
  base : x.cpu.GPR[15] = 0x1607000
  bx : x.cpu.GPR[3].toNat = h
  bound : h ≤ 16*LinkPoll.limit
  tail : memLoad x.cpu.external 0x62a9e0 16 = 10
  nz : NanoTime.mhz x.cpu.external ≠ 0
  rx : RunService.BootRx e sig b i x
  tx : EgressRun.BeforeTx e sig b i x
  mac : EgressRun.Adopted w e sig b i
  zero : FlagZero (traceWith e sig b) i
  paid : Ack.Settled e sig b start h up i x

structure Entered (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start h : Nat) (up : Bool) (i : Nat) (x : PlatformState)
    (j : Nat) (y : PlatformState) : Prop where
  call : NicAdmin.Submit.Call w e 0x123fe88 0x123ff60 0x209322 10 disableBytes y
  si : y.cpu.GPR[6] = 0x123fed8
  cx : y.cpu.GPR[1] = 0x17d78400
  dx : y.cpu.GPR[2] = 0xb2d05e00
  bp : y.cpu.GPR[5] = 0x123ffd0
  bar : y.cpu.GPR[14] = 0xa8000040
  base : y.cpu.GPR[15] = 0x1607000
  bx : y.cpu.GPR[3].toNat = h
  bound : h ≤ 16*LinkPoll.limit
  nz : NanoTime.mhz y.cpu.external ≠ 0
  rx : RunService.BootRx e sig b j y
  history : RxHistory w e sig b i x j y
  zero : FlagZero (traceWith e sig b) j
  paid : Ack.Settled e sig b start h up j y
  control : ControlRun h up e sig i x j y
  caller : CallerSpan w e sig i x j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start h i j : Nat} {up : Bool}

theorem caller (entry : FeatureEntry w e disableReq x y)
    (path : Span e sig (PC.protect (NicExec.Guarded w e sig)) i x j y) :
    CallerSpan w e sig i x j y := by
  have es := path.fold (fun _ a => a.cpu.ES = x.cpu.ES) rfl
    (fun _ _ _ _ prev _ step => (quietES step.1.1).trans prev)
  refine ⟨⟨es,congrArg dfBit entry.flags⟩,path,entry.frame.mono ?_⟩
  intro p hp
  refine ⟨hp.1,?_⟩
  have off := hp.2
  unfold Window at off
  change ¬ Window 0x123ff60 64 p ∧ ¬ Window 0x123fe88 8 p
  unfold Window
  omega

theorem command (entry : FeatureEntry w e disableReq x y)
    (path : CallerSpan w e sig i x j y) (ready : Ready w e x)
    (tail : memLoad x.cpu.external 0x62a9e0 16 = 10) :
    NicAdmin.Submit.Call w e 0x123fe88 0x123ff60 0x209322 10 disableBytes y := by
  have live := NicAdmin.ready_quiet ready entry.live
    (path.path.map fun _ _ _ _ _ s => s.1.1) (path.frame.mono (by
      intro p hp
      refine ⟨Inputs.stable ready.cpu.world (Inputs.tables hp),?_⟩
      unfold BootPT.area at hp
      unfold Window
      omega))
  refine ⟨live,.inr (.inr rfl),entry.pc,entry.sp,entry.rdi,by decide,by decide,
    (path.tail ready.cpu.world).trans tail,by decide,entry.ret.read,?_⟩
  intro n hn
  have reg : (view y).reg 7 = 0x123ff60 := entry.rdi
  rw [← reg]
  exact entry.command n hn

theorem preserve (path : CallerSpan w e sig i x j y) (hw : valid w) :
    Drain.word y = Drain.word x ∧ NanoTime.mhz y.cpu.external = NanoTime.mhz x.cpu.external ∧
    Frame RunService.CounterBytes x.cpu.external y.cpu.external := by
  have slot : Inside Inputs 0x123ffa4 4 := by direct_guard []
  refine ⟨path.frame.load (n := 32) (a := 0x123ffa4) ⟨slot.1,slot.2.1,?_⟩,
    NanoTime.freq_frame (path.frame.mono ?_),(path.controls hw).mono ?_⟩
  · intro p lo hi
    refine ⟨Inputs.stable hw (slot.2.2 p lo hi),?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold Window
    omega
  · intro p hp
    refine ⟨Inputs.stable hw (by grind [Inputs]),?_⟩
    unfold inData at hp
    unfold Window
    omega
  · intro p hp
    refine .inr (.inr ?_)
    unfold RunService.CounterBytes Window at hp
    unfold Window
    omega

theorem enter (hb : Booted pin w e b) (pre : Start w e sig b start h up i x) :
    Resume.PlanCost e sig (PC.protect (Assembly.Tick w e sig b)) 17 i x
      (Entered w e sig b start h up i x) := by
  have plan := FlowCert.disableProtected (i := i) (sig := sig) hb.2.1 pre.ready.toReady
    pre.pc pre.sp pre.bp pre.bar
  apply (plan.history.map (Q := PC.protect (Assembly.Tick w e sig b))
    (fun _ _ _ _ _ step => ⟨.nicGuarded step.1,step.2⟩)).weaken
  rintro j y ⟨path,lo,entry⟩
  have part := caller entry path
  obtain ⟨word,freq,counters⟩ := preserve part hb.1
  have quiet : Span e sig (NicExec.Quiet w e sig) i x j y :=
    path.map fun _ _ _ _ _ s => s.1.1
  obtain ⟨ctrl,credits⟩ := pre.paid.state.throughQuiet quiet
  obtain ⟨hist,zero⟩ := LinkPoll.checkedHistory hb pre.tx pre.mac pre.zero
    (path.map fun _ _ _ _ _ s => ⟨.inl s.1,s.2⟩) (quiet.map fun _ _ _ _ _ s => s.noTx)
  exact ⟨command entry part pre.ready pre.tail,entry.rsi,entry.cx,entry.dx,entry.bp,
    (entry.regs 14 (by decide) (by decide)).trans pre.bar,
    (entry.regs 15 (by decide) (by decide)).trans pre.base,
    (congrArg BitVec.toNat (entry.regs 3 (by decide) (by decide))).trans pre.bx,
    pre.bound,by rw [freq]; exact pre.nz,pre.rx.quiet quiet counters,hist,zero,
    pre.paid.transfer (pre.paid.toSaved.keep ctrl word) (by omega) credits,ctrl,part⟩

end Kernel.Proofs.Direct.NicBar.LinkDisable
