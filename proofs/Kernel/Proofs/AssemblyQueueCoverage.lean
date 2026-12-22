import Kernel.Proofs.RunGuardAdminCoverage
import Kernel.Proofs.QueueBootFeatureFrames
import Kernel.Proofs.AssemblyQueueReturn
import Kernel.Proofs.AssemblyQueueSubmit
import Kernel.Proofs.NicExecCommandFailure
import Kernel.Proofs.FlowCertAdminBar
import Kernel.Proofs.NicExecRssCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicAdmin.Submit
open Kernel.Proofs.Direct.EgressRun (BootCq adminCqOfBoot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {i j k h t start : Nat} {regs r : Regs}
  {sp ptr dst ret : Addr}

structure CqPrefix (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Nat) (x : PlatformState) : Prop where
  cq : BootCq e sig b i x
  prior : RunIngress.BootCoverage e sig b i
  before : BeforePost e sig b i x
  poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external

def CoveredFailure (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (t : Nat) (regs : Regs) (i : Nat) (x : PlatformState) : Prop :=
  Failed w e sig b t regs i x ∧ RunIngress.BootCoverage e sig b i ∧ BeforePost e sig b i x ∧
    DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external

private theorem CqPrefix.quiet (p : CqPrefix e sig b i x)
    (steps : Span e sig (Quiet w e sig) i x j y) :
    RunIngress.BootCoverage e sig b j ∧ BeforePost e sig b j y ∧
      DmaRun.PollReady y.nic.cfg y.nic.dev y.cpu.external := by
  have acq := Quiet.acqSpan steps p.before.dma
  have checked := p.before.noBuffers.coverPoll p.poll acq
  exact ⟨p.before.extendCoverage p.prior checked,p.before.through steps (fun q => q.commandEdge),
    (p.poll.through p.before.dma acq).2⟩

theorem CqPrefix.advance (p : CqPrefix e sig b i x) (ring : BootCq e sig b j y)
    (steps : Span e sig (Quiet w e sig) i x j y) : CqPrefix e sig b j y := by
  obtain ⟨prior,before,ready⟩ := p.quiet steps
  exact ⟨ring,prior,before,ready⟩

theorem CqPrefix.failed (p : CqPrefix e sig b i x) (path : Queue.CallerSpan w e sig i x j y)
    (failed : Failed w e sig b t regs j y) : CoveredFailure w e sig b t regs j y :=
  ⟨failed,p.quiet (w := w) (path.path.map fun _ _ _ _ _ q => q.1.1)⟩

theorem CqPrefix.returned (p : CqPrefix e sig b i x) (hb : Booted pin w e b)
    (q : Returned w e sig sp ptr dst ret h i x j y)
    (cur : Cursor w e sig b t regs start h i x) (call : Call w e sp ptr ret h (request h) x) :
    CqPrefix e sig b j y := by
  obtain ⟨_,_,issued,poll⟩ := q.cut
  have publish := issued.signal.cover p.before cur.pre.idle cur.pre.head
    (by have := q.watch.hi; omega) (safeRequest q.watch.lo q.watch.hi)
  have active := p.before.through issued.signal.commands fun cmd => cmd
  have waiting := active.noBuffers.coverPoll issued.armed.polling.ready
    (pollSpan (w := w) active.dma (poll.map fun _ _ _ _ _ u => u.1))
  exact ⟨q.bootCq hb (adminCqOfBoot hb) cur call p.cq,
    p.before.extendCoverage p.prior (publish.trans waiting),
    active.through poll (fun u => u.1.pre.commandEdge),.boot (.ofWatching q.watch)⟩

theorem CqPrefix.feature (p : CqPrefix e sig b i x) (hb : Booted pin w e b)
    (s : Features.SpanAt w e sig r i x j y) : CqPrefix e sig b j y :=
  p.advance (w := w) (s.bootCq hb p.cq) (s.path.map fun _ _ _ _ _ q => q.1.1)

theorem CqPrefix.caller (p : CqPrefix e sig b i x) (hb : Booted pin w e b)
    (s : Queue.CallerSpan w e sig i x j y) : CqPrefix e sig b j y :=
  p.advance (w := w) (s.bootCq hb p.cq) (s.path.map fun _ _ _ _ _ q => q.1.1)

section
open Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals

omit [Kernel.Proofs.NetworkConfig] in
private theorem creditIdle {cfg : Ena.Config} {d : Ena.Device} {m : Ram} {v : UInt32}
    (bar : barEvents cfg m = [⟨Reg.aenqHead,v⟩]) (idle : d.ctrl.adminTail = none) :
    (DmaRun.captureStep cfg d m).nic.ctrl.adminTail = none := by
  let a := setReg (beginStep cfg d m) Reg.aenqHead sentinel.toNat
  have same : a.nic = d :=
    (Service.Shadow.write (beginStep cfg d m) (off := Reg.aenqHead) (by decide) _).1
  have free : a.nic.ctrl.adminTail = none := by rw [same,idle]
  simp only [DmaRun.captureStep,bar,List.foldl_cons,List.foldl_nil,handle,
    show (Reg.aenqHead == Reg.devCtl) = false by decide,
    show (Reg.aenqHead == Reg.mmioRead) = false by decide,
    show (Reg.aenqHead == Reg.aqDb) = false by decide,
    beq_self_eq_true,Bool.false_eq_true,ite_false,ite_true]
  repeat' split
  all_goals exact free

end

theorem CqPrefix.paid (p : CqPrefix e sig b i x) (hb : Booted pin w e b)
    (s : Features.Paid w e sig r i x j y) (free : x.nic.dev.ctrl.adminTail = none)
    (after : Between 4 y.nic.dev) : CqPrefix e sig b j y := by
  obtain ⟨k,a,o,rfl,path,step,event⟩ := s.credit.observed
  obtain ⟨pre,idle,_,prior⟩ := p.before.noBuffers.coverFree free path
    fun q => ⟨q.quiet.tracked.quiet.2.2,q.quiet.commandEdge⟩
  have act : CommandEdge e sig k a y o := .door (.inr rfl) event step.ram
  have bar := (DmaRun.poll_result step.edge step.ram).1.trans event
  have checked := pre.guards step.edge act step.ram (DmaRun.AdminGuard.empty (creditIdle bar idle))
  have here := p.before.through path fun q => q.quiet.commandEdge
  have next := (here.edge step.edge act).1
  exact ⟨s.bootCq hb p.cq,p.before.extendCoverage p.prior (prior.snoc step.edge checked),
    next,.boot (.ofBetween after next.admin next.aenq)⟩

theorem CqPrefix.rss (p : CqPrefix e sig b i x) (s : Queue.RssCall w e sig b r i x j y)
    (ring : BootCq e sig b j y) (idle : Between 9 x.nic.dev) : CqPrefix e sig b j y := by
  obtain ⟨_,_,pre,_,post,_⟩ := s.entry
  obtain ⟨mid,free,_,early⟩ := p.before.noBuffers.coverFree idle.idle pre
    fun q => ⟨q.1.1.tracked.quiet.2.2,q.1.1.commandEdge⟩
  obtain ⟨_,_,_,late⟩ := mid.coverFree free post fun q => by
    obtain ⟨_,bus,bar⟩ := q.1.1.retiredBar
    exact ⟨q.1.1.live.quiet.2.2,.quiet q.1.1.live.quiet.2.2 ⟨_,bus.ram,bar⟩⟩
  have between := idle.through p.before.dma pre fun q => q.1.1.tracked.quiet.2.2
  have after := between.through mid.dma post fun q => q.1.1.live.quiet.2.2
  exact ⟨ring,p.before.extendCoverage p.prior (early.trans late),s.before,
    .boot (.ofBetween after s.before.admin s.before.aenq)⟩

theorem CqPrefix.reject (p : CqPrefix e sig b j y) (hb : Booted pin w e b)
    (q : Returned w e sig sp ptr dst ret h i x j y) (cur : Cursor w e sig b t regs start h i x)
    (fr : Frame (CallerByte w) x.cpu.external y.cpu.external)
    (test : Features.Tested w e sig r 0x209c19 j y k z) :
    Resume.Plan e sig (Assembly.Tick w e sig b) k z (CoveredFailure w e sig b t regs) := by
  apply ((test.reject hb.2.1).plan.map (Q := Assembly.Tick w e sig b)
    (fun _ _ _ _ _ u => .nicGuarded u.1)).weaken
  intro l d down
  have rest : Queue.CallerSpan w e sig j y l d :=
    ⟨test.strings.trans down.fields,test.path.trans down.path,
      (test.stable.trans down.frame).mono fun _ hp => hp.1⟩
  exact p.failed rest (q.failure hb cur fr rest down.ready down.sp down.pc)

end Kernel.Proofs.Direct.NicExec.Admin
