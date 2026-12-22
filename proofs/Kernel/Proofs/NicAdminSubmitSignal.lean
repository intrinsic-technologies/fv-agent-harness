import Kernel.Proofs.NicAdminSubmitPlan
import Kernel.Proofs.NicBarControlMem
import Kernel.Proofs.NicBarRxCheck
import Kernel.Proofs.ColdGuardPagingNicBarPC
import Kernel.Proofs.NicExecPrePostInputs
import Kernel.Proofs.DmaRunPollReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert Kernel.Proofs.Checked.Ena
open EntryRestore.Handoff (StringStep)
open scoped Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d x y z model : PlatformState} {s a ret : Addr} {h i j k : Nat}
  {o : StepObs} {cmd : ByteArray}

def sentRam (x : PlatformState) (h : Nat) :=
  NicBar.store x.cpu.external Reg.aqDb (BitVec.ofNat 32 (h+1))

omit [Kernel.Proofs.NetworkConfig] in
theorem sentRam.inputs (x : PlatformState) (h : Nat) :
    Frame AdminInput x.cpu.external (sentRam x h) := by
  refine Frame.afterWrite x.cpu.external 0xa800002c (BitVec.ofNat 32 (h+1)) (.refl _)
    (by decide) ?_
  intro p hp lo _
  have := hp.dma.bounds
  change 0xa800002c ≤ p.toNat at lo
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem sentRam.config (x : PlatformState) (h : Nat) :
    Frame NicBar.ConfigBytes x.cpu.external (sentRam x h) :=
  (NicBar.control_store x.cpu.external (BitVec.ofNat 32 (h+1))
    (off := Reg.aqDb) (by unfold NicBar.OtherWord; decide)).mono fun _ hp => .inl hp

theorem bellEvent (issued : NicBar.Retirement w e sig 0x209e16 Reg.aqDb (.reg 0) k x y o)
    (hh : h < 13) (ax : x.cpu.GPR[0] = bump (h+1)) :
    retiredMemory e (raiseSignal (sig k) x) = some (sentRam x h) ∧
    o.mmioWrites = [⟨Reg.aqDb,(h+1).toUInt32⟩] := by
  have value : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (h+1) := by
    change x.cpu.GPR[0].setWidth 32 = _
    rw [ax,bump,BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)]
  have small : ∀ n : Fin 13, (BitVec.ofNat 32 (n.val+1)).toNat.toUInt32 =
      (n.val+1).toUInt32 ∧ (n.val+1).toUInt32 ≠ sentinel := by decide +kernel
  obtain ⟨eq,ok⟩ := small ⟨h,hh⟩
  change (BitVec.ofNat 32 (h+1)).toNat.toUInt32 = (h+1).toUInt32 at eq
  change (h+1).toUInt32 ≠ sentinel at ok
  exact ⟨by rw [issued.ram,value,sentRam],by rw [issued.trigger (by decide),value,eq,ite_eq_right ok]⟩

structure Fired (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (h : Nat) (cmd : ByteArray) (i : Nat) (b : PlatformState) (k : Nat)
    (x y : PlatformState) (o : StepObs) : Prop where
  pauses : Span e sig (NicExec.Guarded w e sig) i b k x
  cfg : x.nic.cfg = b.nic.cfg
  bar : Frame (Service.Shadow.Rest b.nic.cfg) b.cpu.external x.cpu.external
  issued : NicBar.Retirement w e sig 0x209e16 Reg.aqDb (.reg 0) k x y o
  retired : retiredMemory e (raiseSignal (sig k) x) = some (sentRam x h)
  event : o.mmioWrites = [⟨Reg.aqDb,(h+1).toUInt32⟩]
  inputs : Frame AdminInput b.cpu.external (sentRam x h)
  wireBytes : AqBytes (sentRam x h) h (wire h cmd)
  preserved : h < 10 → Frame AdminInput b.cpu.external y.cpu.external

theorem Fired.registers (f : Fired w e sig h cmd i b k x y o)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (events : NicBar.AenqRegs b.nic.cfg b.cpu.external) :
    NicBar.AdminRegs x.nic.cfg (sentRam x h) ∧ NicBar.AenqRegs x.nic.cfg (sentRam x h) := by
  rw [f.cfg]
  exact ⟨(regs.frame f.bar).keep (sentRam.config x h),
    (events.frame f.bar).keep (sentRam.config x h)⟩

theorem Fired.adminEdge (f : Fired w e sig h cmd i b k x y o) (idle : AdminIdle b.nic.dev)
    (head : b.nic.dev.adminHead = h) (wire : NicAdmin.wire h cmd = NicAdmin.earlyWire h)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (events : NicBar.AenqRegs b.nic.cfg b.cpu.external) : NicAdmin.AdminEdge e sig k x y o := by
  obtain ⟨dev,_⟩ := idle.quiet f.pauses
  have small : x.nic.dev.adminHead < 3 := by rw [dev]; exact idle.head
  have hx : x.nic.dev.adminHead = h := by rw [dev]; exact head
  have raised := (raised_fields (sig k) x).1
  have value : (h+1).toUInt32.toNat = x.nic.dev.adminHead + 1 := by
    rw [hx]
    have lt : h + 1 < 2^32 := by omega
    exact Nat.mod_eq_of_lt lt
  refine ⟨small,.inr ⟨_,f.event,value⟩,.inl (by rw [dev]; exact idle.free),
    .inr ⟨_,f.retired,?_,?_⟩⟩
  · rw [raised]
    exact (f.registers regs events).1
  · rw [raised,hx,← wire]
    exact f.wireBytes

theorem Fired.early (f : Fired w e sig h cmd i b k x y o) (idle : AdminIdle b.nic.dev) :
    x.nic.dev = b.nic.dev ∧
    (b.nic.dev.adminHead = h → NicAdmin.wire h cmd = NicAdmin.earlyWire h →
      NicBar.AdminRegs b.nic.cfg b.cpu.external → NicBar.AenqRegs b.nic.cfg b.cpu.external →
      Span e sig (RunMac.Admin e sig) i b (k+1) y) := by
  obtain ⟨dev,prior⟩ := idle.quiet f.pauses
  refine ⟨dev,fun head wire regs events => ?_⟩
  have bar : NicBar.Checked w e sig k x y o := .inr ⟨_,_,_,f.issued⟩
  exact prior.snoc f.issued.edge ⟨f.adminEdge idle head wire regs events,.bar bar⟩

structure Sent (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (h : Nat) (cmd : ByteArray) (i : Nat) (b : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : NicBar.Ready w e y
  pc : y.cpu.RIP = 0x209e16
  regs : y.cpu.GPR = b.cpu.GPR
  strings : StringStep b y
  frame : Frame (NicAdmin.Protected w) b.cpu.external y.cpu.external
  last : ∃ k x o, j = k+1 ∧ Fired w e sig h cmd i b k x y o

omit [Kernel.Proofs.NetworkConfig] in
private theorem preparedIdle (nb : NicExec.NoBuffers x) {m : Ram}
    (events : NicExec.Admin.CommandEvents (barEvents x.nic.cfg m)) (i : Ena.Input) :
    let s := prepareService x.nic.cfg x.nic.dev m i (barEvents x.nic.cfg m)
    s.nic.ctrl.txTail = none ∧ s.nic.ctrl.txPending = [] := by
  have cap := nb.idle.capture events
  have after := cap.control i
  have prepared := after.same (NicExec.Admin.prepared_device x.nic.cfg x.nic.dev m i after.idle)
  exact ⟨prepared.idle.tail,prepared.idle.pending⟩

private theorem pausesKeep (nb : NicExec.NoBuffers b)
    (path : Span e sig (NicExec.Guarded w e sig) i b k x) : NicExec.NoBuffers x := by
  refine path.fold (fun _ z => NicExec.NoBuffers z) nb ?_
  rintro _ a c obs pre step g
  obtain ⟨r,ret,fr⟩ := g.1.retired
  exact (pre.edge step (.quiet g.1.tracked.quiet.2.2 ⟨r,ret,fr.mono fun _ hp => .inr hp⟩)).1

theorem AtBell.sent (p : AtBell w e s a ret h cmd z c b) (hh : h < 13)
    (quiet : FlowCert.AdminQuiet b) (empty : h < 10 → NicExec.NoBuffers b) (path : Span e sig (PC.protect (NicBar.Checked w e sig)) i b j y)
    (out : NicBar.Result w e sig 0x209e16 0x2c (.reg 0) i b j y) :
    Sent w e sig h cmd i b j y := by
  obtain ⟨k,x,o,atK,pauses,mt,_,edge,issued⟩ := out.last
  have before := pauses.map (Q := NicExec.Guarded w e sig) fun _ _ _ _ _ irq =>
    ⟨irq.quiet,NicBar.Checked.safeJournal (w := w) (.inl irq)⟩
  obtain ⟨cfg,bar⟩ := preAqBar (w := w) (before.map fun _ _ _ _ _ u => .inl u) p.ready.precise
  have regs : x.cpu.GPR = b.cpu.GPR := mt.regs
  obtain ⟨retired,event⟩ := bellEvent issued hh (by rw [regs,p.value])
  have inputs := (AdminInput.guarded before quiet).trans (sentRam.inputs x h)
  have after (lt : h < 10) : Frame AdminInput (sentRam x h) y.cpu.external := by
    have nb := pausesKeep (empty lt) before
    have guard : NicExec.CommandEdge e sig k x y o := .door (.inl rfl) event retired
    obtain ⟨ev,_⟩ := DmaRun.poll_result edge retired
    have events : NicExec.Admin.CommandEvents (barEvents x.nic.cfg (sentRam x h)) := by
      rw [ev]
      exact guard.events
    exact AdminInput.afterService edge issued.before.dma retired (nb.inputs edge guard)
      (preparedIdle nb events (e.nicInput x.stepNum))
  have str := StringStep.through path (fun _ _ _ _ u => .bar u.1)
  exact ⟨out.ready,out.pc,out.regs,str,bar_frame out,k,x,o,atK,
    before,cfg,bar,issued,retired,event,inputs,
    p.wireBytes.frame (by omega) (inputs.mono fun _ hp => .inl hp),fun lt => inputs.trans (after lt)⟩

theorem AtBell.ring (p : AtBell w e s a ret h cmd z c b)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (quiet : FlowCert.AdminQuiet b)
    (empty : h < 10 → NicExec.NoBuffers b) :
    Resume.PlanCost e sig (PC.protect (NicBar.Checked w e sig)) 1 i b
      (Sent w e sig h cmd i b) := by
  have plan := NicBar.ip209e14.plan (i := i) (sig := sig) he p.ready p.pc p.db
  apply (NicBar.protectCost plan p.ready.cpu.free
    (fun eq => NicBar.ip209e14.notExec (p.pc.symm.trans eq))).history.weaken
  rintro j y ⟨path,_,out⟩
  exact p.sent hh quiet empty path out

theorem Sent.advance (out : Sent w e sig h cmd i b j y) (idle : AdminIdle b.nic.dev)
    (cur : RunMac.Cursor w e sig model i b) (hist : NicAdmin.History w e sig model i b)
    (head : b.nic.dev.adminHead = h) (wire : NicAdmin.wire h cmd = NicAdmin.earlyWire h)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (events : NicBar.AenqRegs b.nic.cfg b.cpu.external) :
    RunMac.Cursor w e sig model j y ∧ NicAdmin.History w e sig model j y ∧
      Span e sig (RunMac.Admin e sig) i b j y := by
  obtain ⟨k,x,o,rfl,fired⟩ := out.last
  have admin := (fired.early idle).2 head wire regs events
  obtain ⟨fresh,next⟩ := cur.fresh.admin out.ready.cpu.world hist admin
  exact ⟨⟨fresh,next.covers,next.state⟩,next,admin⟩

end Kernel.Proofs.Direct.NicAdmin.Submit
