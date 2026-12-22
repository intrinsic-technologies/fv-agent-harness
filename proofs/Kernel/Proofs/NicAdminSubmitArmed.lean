import Kernel.Proofs.NicAdminSubmitPrepare
import Kernel.Proofs.DmaRunFuture
import Kernel.Proofs.RunServiceRuntime
import Kernel.Proofs.NicBarControlWords
import Kernel.Proofs.DmaRunPollReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert Kernel.Proofs.Checked.Ena
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d x y model : PlatformState} {s a ret : Addr} {i j k l h n : Nat}
  {o : StepObs} {cmd : ByteArray} {m r : Ram}

def ClearFrom (h : Nat) (m : Ram) : Prop := ∀ n, h ≤ n → n < 13 → DmaRun.Marker n m

omit [Kernel.Proofs.NetworkConfig] in
theorem ClearFrom.initial (pages : initialized 7 m) : ClearFrom 0 m := by
  intro head _ _
  unfold DmaRun.Marker
  apply BusMemory.ValueAt.ram _ rfl
  intro j hj
  have zero : j = 0 := by omega
  subst j
  have byte := (DmaRun.acq_inside head 3 1 (by decide)).byte 0 (by decide)
  change 0x1602000 ≤ (bump (slot head)+3+BitVec.ofNat 64 0).toNat ∧
    (bump (slot head)+3+BitVec.ofNat 64 0).toNat < 0x1602800 at byte
  exact pages (bump (slot head)+3+BitVec.ofNat 64 0) (by unfold Window; omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem ClearFrom.frame (marks : ClearFrom h m) (fr : Frame DmaRun.AcqArea m r) :
    ClearFrom h r := fun n lo hi => (marks n lo hi).frame fr

structure Armed (h : Nat) (x : PlatformState) : Prop where
  polling : DmaRun.Polling h x
  later : ClearFrom (h+1) x.cpu.external

theorem Armed.through (pre : Armed h x) (path : Span e sig (PollEdge w e sig) k x j y) :
    Armed h y := by
  have checked := pollSpan pre.polling.dma path
  exact ⟨pre.polling.through checked,fun n lo hi =>
    (pre.polling.later (pre.later n lo hi) lo (by omega) checked).2⟩

theorem Fired.later (f : Fired w e sig h cmd i b k x y o)
    (head : b.nic.dev.adminHead = h) (free : b.nic.dev.ctrl.adminTail = none)
    (marks : ClearFrom h b.cpu.external) (pre : DmaRun.PollReady b.nic.cfg b.nic.dev b.cpu.external)
    (capture : DmaRun.PollReady x.nic.cfg
      (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).nic
      (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).ram) :
    ClearFrom (h+1) y.cpu.external := by
  have dma := f.issued.before.dma
  have old : b.nic.cfg.dma = c6iMetalLayout.nicDma := by rw [← f.cfg,dma]
  have pauses := pollSpan (w := w) old (f.pauses.map fun _ _ _ _ _ g => .inl g)
  obtain ⟨same,acq,_⟩ := DmaRun.acq_through old free pauses pre
  have eq : x.nic.dev.adminHead = h := (congrArg Ena.Device.adminHead same).trans head
  have prior : ClearFrom h (sentRam x h) :=
    marks.frame (acq.trans (DmaRun.bar_acq x.cpu.external (off := Reg.aqDb) (by decide) (BitVec.ofNat 32 (h+1))))
  obtain ⟨ev,_,_,_⟩ := DmaRun.poll_result f.issued.edge f.retired
  have bar : barEvents x.nic.cfg (sentRam x h) = [⟨Reg.aqDb,(h+1).toUInt32⟩] := ev.trans f.event
  have safe : ∀ u ∈ barEvents x.nic.cfg (sentRam x h), u.offset ≠ Reg.devCtl := by
    rw [bar]
    intro u hit
    rw [List.mem_singleton.mp hit]
    exact show Reg.aqDb ≠ Reg.devCtl by decide
  obtain ⟨targets,_⟩ := capture.service dma (e.nicInput x.stepNum) (e.rxFrames x.stepNum) safe
  intro n lo hi
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp f.issued.edge
  let z := raiseSignal (sig k) x
  have nic : z.nic = x.nic := (raised_fields _ _).1
  have clock : z.stepNum = x.stepNum := (raised_fields _ _).2.2.1
  have memEq : t.external.ram = sentRam x h := Option.some.inj (bus.ram.symm.trans f.retired)
  have pinning : z.nic.cfg.dma = c6iMetalLayout.nicDma := by rw [nic,dma]
  have before : z.nic.dev.adminHead < n := by rw [nic,eq]; omega
  have targets' : DmaRun.ServiceTargets z.nic.cfg z.nic.dev t.external.ram (e.nicInput z.stepNum) := by
    rw [nic,clock,memEq]
    exact targets
  have single : DmaRun.SingleAdmin (DmaRun.captureStep z.nic.cfg z.nic.dev t.external.ram).nic := by
    rw [nic,memEq]
    exact capture.single
  rw [← memEq] at prior
  exact (prior n (by omega) hi).service pinning (e.nicInput z.stepNum)
    (e.rxFrames z.stepNum) before (by omega) targets' single

theorem Sent.armed (sent : Sent w e sig h cmd i b j y)
    (small : h < 13) (head : b.nic.dev.adminHead = h) (clean : b.nic.dev.ctrl.failed = false)
    (free : b.nic.dev.ctrl.adminTail = none)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external) (marks : ClearFrom h b.cpu.external)
    (pre : DmaRun.PollReady b.nic.cfg b.nic.dev b.cpu.external)
    (capture : ∀ {k x z o}, Fired w e sig h cmd i b k x z o →
      DmaRun.PollReady x.nic.cfg (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).nic
        (DmaRun.captureStep x.nic.cfg x.nic.dev (sentRam x h)).ram) :
    Armed h y := by
  obtain ⟨_,_,_,_,f⟩ := sent.last
  exact ⟨f.polling small head clean free regs (marks h (Nat.le_refl _) small) pre (capture f),
    f.later head free marks pre (capture f)⟩

theorem Sent.beforePost (sent : Sent w e sig h cmd i b j y)
    (start : NicExec.BeforePost e sig model i b) :
    NicExec.BeforePost e sig model j y ∧ Frame RunService.CqPage b.cpu.external y.cpu.external := by
  obtain ⟨k,x,o,rfl,f⟩ := sent.last
  obtain ⟨prior,memory⟩ := start.guarded f.pauses
  have protects : NicExec.CommandKeep e sig k x y o := .door (.inl rfl) f.event f.retired
  obtain ⟨t,bus,_⟩ := retired_iff.mp f.issued.edge
  obtain ⟨next,after⟩ := prior.edge f.issued.edge protects.edge
  exact ⟨next,memory.trans ((protects.bus bus).trans (after t bus))⟩

structure Signalled (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (s a ret : Addr) (h : Nat) (cmd : ByteArray) (i : Nat) (b : PlatformState)
    (j : Nat) (y : PlatformState) : Prop where
  atBell : ∃ l c d, Span e sig (PC.protect (PreAq w e sig)) i b l d ∧
    AtBell w e s a ret h cmd b c d ∧ Preserved h b d ∧
    Span e sig (PC.protect (NicBar.Checked w e sig)) l d j y ∧ Sent w e sig h cmd l d j y

theorem Signalled.beforePost (out : Signalled w e sig s a ret h cmd i b j y)
    (lt : h < 10) (start : NicExec.BeforePost e sig model i b) :
    NicExec.BeforePost e sig model j y ∧ Frame RunService.CqPage b.cpu.external y.cpu.external := by
  obtain ⟨_,_,_,path,_,kept,_,sent⟩ := out.atBell
  have before := start.through path fun chk => .quiet chk.1.live.quiet.2.2 chk.1.retiredBar
  obtain ⟨next,fr⟩ := sent.beforePost before
  exact ⟨next,(kept.rx lt).trans fr⟩

theorem Signalled.early (out : Signalled w e sig s a ret h cmd i b j y)
    (q : Call w e s a ret h cmd b)
    (idle : AdminIdle b.nic.dev) (cur : RunMac.Cursor w e sig model i b)
    (hist : NicAdmin.History w e sig model i b) (pc : PC.Before (traceWith e sig model) i)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (events : NicBar.AenqRegs b.nic.cfg b.cpu.external)
    (head : b.nic.dev.adminHead = h) (clean : b.nic.dev.ctrl.failed = false)
    (marks : ClearFrom h b.cpu.external)
    (wire : NicAdmin.wire h cmd = NicAdmin.earlyWire h) :
    Launched w e sig model s a ret h cmd i b j y ∧ Armed h y := by
  obtain ⟨l,c,d,path,bell,kept,finish,sent⟩ := out.atBell
  obtain ⟨next,latest,prior,dev,ar,ev,admin⟩ := beforeDoorbell path q.ready idle cur hist pc regs events
  obtain ⟨cursor,hist',step⟩ := sent.advance (dev.symm ▸ idle) next latest
    (by rw [dev,head]) wire ar ev
  obtain ⟨k,x,o,_,f⟩ := sent.last
  obtain ⟨reg',ev'⟩ := f.kept ar ev
  have hh := q.bound
  have early : h < 10 := by have := idle.head; omega
  have armed := sent.armed hh (by rw [dev,head]) (by rw [dev,clean])
    kept.ready.free ar (marks.frame kept.acq)
    (.early ⟨ar,fun t hit => by rw [kept.ready.free] at hit; contradiction,
      (dev.symm ▸ idle).early,fun live => absurd kept.ready.free live⟩)
    (fun f => .early (f.earlyCapture (dev.symm ▸ idle) (by rw [dev,head]) wire ar ev))
  exact ⟨⟨sent.ready,sent.pc,bell.strings.trans sent.strings,cursor,hist',
    prior.through next.state next.covers finish,admin.trans step,reg',ev',
    bell.wireBytes.frame (by omega) ((f.preserved early).mono fun _ hp => .inl hp),
    bell.data.trans ((f.preserved early).mono fun _ hp => hp.input),
    ⟨l,c,d,bell,dev,ar,ev,next,sent⟩,
    f.earlyPoll (dev.symm ▸ idle) (by rw [dev,head]) wire ar ev⟩,armed⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
