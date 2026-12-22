import Kernel.Proofs.PortCodecMacBar
import Kernel.Proofs.NicExecCommandRun
import Kernel.Proofs.NicExecFeatureCredit
import Kernel.Proofs.NicExecRssCall
import Kernel.Proofs.NicExecRssSchedule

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

theorem AtBell.ringOrdinary (p : AtBell w e s a ret h cmd z c b)
    (he : EnvValid c6iMetalLayout e) (hh : h < 13) (quiet : FlowCert.AdminQuiet b)
    (empty : h < 10 → NicExec.NoBuffers b) :
    Resume.PlanCost e sig (NicBar.CommandBar w e sig) 1 i b
      (Sent w e sig h cmd i b) := by
  have plan := NicBar.ip209e14.commandCost (i := i) (sig := sig) he (.inl rfl) p.ready p.pc p.db
  apply plan.history.weaken
  rintro j y ⟨raw,_,out⟩
  have path := raw.map (Q := PC.protect (NicBar.Checked w e sig)) fun _ _ _ _ _ q => q.1
  exact p.sent hh quiet empty path out

end Kernel.Proofs.Direct.NicAdmin.Submit

namespace Kernel.Proofs.Direct.NicExec.Admin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open NicAdmin FlowCert NicBar
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {cfg : Ena.Config} {m n : Ram} {s a t : Kernel.Proofs.Checked.Ena.Step cfg m} {d z : Ena.Device}
  {e : PlatformEnv} {sig : SignalSchedule} {x y : PlatformState} {o : StepObs} {h k : Nat}

open Kernel.Spec.Statement Registry Submit
variable {w : InitialWorld} {b : PlatformState} {i j : Nat} {sp ptr dst ret : Addr}

theorem Ready.signalOrdinary (p : Ready h b) (he : EnvValid c6iMetalLayout e)
    (call : Call w e sp ptr ret h (request h) b) :
    Resume.PlanCost e sig (CommandStep w e sig) 116 i b
      (Issued w e sig sp ptr ret h i b) := by
  have start := call.prepareEvents (sig := sig) (i := i) he (p.pre.submit p.state.dma p.admin p.aenq) p.state
  refine (start.history.map (Q := CommandStep w e sig)
    (fun _ _ _ _ _ u => ⟨⟨u.1.read,u.2⟩, .quiet u.1.live.quiet.2.2 u.1.retiredBar⟩)).bind (m := 1) ?_
  rintro l d ⟨prior,_,⟨c,bell⟩,keep,run⟩
  have ring := bell.ringOrdinary (sig := sig) (i := l) he call.bound keep.ready.quiet keep.ready.empty
  apply (ring.history.map (Q := CommandStep w e sig) (fun _ _ _ _ _ u => .bar u)).weaken
  rintro j y ⟨bars,_,signal⟩
  have finish := bars.map (Q := PC.protect (NicBar.Checked w e sig)) fun _ _ _ _ _ u => u.1
  have original : Signalled w e sig sp ptr ret h (request h) i b j y :=
    ⟨l,c,d,prior,bell,keep,finish,signal⟩
  have left := prior.map (Q := PC.protect (ReadCheck w e sig))
    fun _ _ _ _ _ u => ⟨u.1.read,u.2⟩
  have path := left.trans (bars.map fun _ _ _ _ _ u => (CommandStep.bar u).1)
  have pre := p.pre.through p.state.dma prior fun q => q.1.live.quiet.2.2
  obtain ⟨watch,arm,paid,events⟩ := sent signal pre run.state p.lo p.hi
    (fun eq => run.credits.trans (p.credit eq)) (run.admin p.admin) (run.aenq p.aenq)
    (fun eq => AdminData.zero bell.data (p.zero eq)) (p.marks.frame keep.acq)
  exact ⟨original,arm,watch,paid.trans run.credits,run.trace.trans events,path⟩

theorem Ready.runOrdinary (p : Ready h b) (he : EnvValid c6iMetalLayout e)
    (call : Call w e sp ptr ret h (request h) b) (si : b.cpu.GPR[6] = dst)
    (buf : ReplyBuffer sp dst) (count : b.cpu.GPR[1] = 0x17d78400)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) (low : ret.toNat < 2^30) :
    Resume.Plan e sig (CommandStep w e sig) i b
      (Returned w e sig sp ptr dst ret h i b) := by
  refine (p.signalOrdinary (sig := sig) (i := i) he call).plan.bind ?_
  intro k x q
  have speed := frequency call buf (q.signal.saved call.slot dst).frame
  have poll := q.signal.poll he call.slot si buf count (by rw [speed]; exact nz) q.armed.polling low
  have logged := BootPair.planPairedWith (w := w)
    (H := Span e sig (PC.protect (PollEdge w e sig)) k x) poll (.zero _ _)
    (fun edge step path => ⟨step.1.pre.read.modelReplay,path.snoc edge step⟩)
  apply (logged.map (Q := CommandStep w e sig)
    (fun _ _ _ _ _ u => ⟨⟨u.1.1.pre.read,u.1.2⟩, .quiet u.1.1.pre.live.quiet.2.2 u.1.1.pre.retiredBar⟩)).weaken
  exact fun done => q.finish done.2 done.1

end Kernel.Proofs.Direct.NicExec.Admin

namespace Kernel.Proofs.Direct.NicExec.Features
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d : PlatformState} {i j k : Nat} {r : Regs}

theorem Tested.payOrdinary (out : Tested w e sig r 0x209b9a i b j c) (he : EnvValid c6iMetalLayout e)
    (base : b.cpu.GPR[12] = 0xb2d05e00) (tail : memLoad b.cpu.external 0x62a9e0 16 = 4)
    (state : NicBar.EventState 0 false c) (active : c.nic.dev.resetting = false)
    (groups : c.nic.dev.ctrl.groups = 0x1f) :
    Resume.PlanCost e sig (NicBar.CommandBar w e sig) 1 j c (Paid w e sig r j c) := by
  have hx : (view c).reg 12 = 0xb2d05e00 := out.base.trans base
  apply (NicBar.ip209b9a.commandCost (i := j) (sig := sig) he (.inr rfl) out.ready out.pc hx).history.weaken
  rintro k d ⟨bars,_,post⟩
  have path := bars.map (Q := PC.protect (NicBar.Checked w e sig)) fun _ _ _ _ _ q => q.1
  have credit : NicBar.Credit w e sig 0x209ba6 (.imm 16) 0 j c k d := post.credit (by decide) rfl
  obtain ⟨ctrl,paid⟩ := credit.control state active (.inl (by rw [groups]; decide)) (by decide)
  obtain ⟨_,_,_,_,_,_,stable,_,ret⟩ := post.last
  have frame : Frame (NicAdmin.Protected w) c.cpu.external d.cpu.external :=
    (stable.mono fun _ hp => hp.1).trans (ret.frame.mono fun _ hp => hp.2)
  have hw := post.ready.cpu.world
  have keep : ∀ p, Inputs p → NicAdmin.Protected w p :=
    fun p hp => ⟨Inputs.stable hw hp,NicBar.regionOutside hw p (.inl (.inr (.inr hp)))⟩
  have hit : Inside Inputs 0x62a9e0 2 := by direct_guard []
  refine ⟨credit,post.pc,by rw [post.regs,out.sp],by rw [post.regs,out.bp],
    out.saved.frame (frame.mono ?_),
    (frame.load (n := 16) (hit.mono keep)).trans ((tailFrame hw out.frame).trans tail),
    path,StringStep.through path (fun _ _ _ _ h => .bar h.1),frame,ctrl,paid⟩
  intro p hp
  apply keep
  left
  unfold Window at hp
  unfold Workspace
  omega

theorem Tested.submitMtuOrdinary (out : Tested w e sig r 0x209b9a i b j c) (he : EnvValid c6iMetalLayout e)
    (base : b.cpu.GPR[12] = 0xb2d05e00) (tail : memLoad b.cpu.external 0x62a9e0 16 = 4)
    (state : NicBar.EventState 0 false c) (active : c.nic.dev.resetting = false)
    (groups : c.nic.dev.ctrl.groups = 0x1f) :
    Resume.PlanCost e sig (Admin.CommandStep w e sig) 18 j c (fun k d =>
      ∃ l z, Paid w e sig r j c l z ∧ Sent w e sig r 4 FlowCert.setMtuReq l z k d) := by
  have bar := out.payOrdinary he base tail state active groups
  refine Resume.PlanCost.bind (n := 1) (m := 17)
    (bar.map (Q := Admin.CommandStep w e sig) fun _ _ _ _ _ chk =>
      .bar chk) ?_
  intro l z mid
  have req := setMtu (i := l) (sig := sig) he mid.credit.result.ready mid.pc mid.sp mid.bp mid.saved mid.tail
  exact (req.map (Q := Admin.CommandStep w e sig) fun _ _ _ _ _ chk =>
    .guarded chk).weaken fun next => ⟨l,z,mid,next⟩

end Kernel.Proofs.Direct.NicExec.Features

namespace Kernel.Proofs.Direct.NicExec.Queue
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {i j : Nat} {r : Regs} {m : Ram}

theorem rssOrdinary (he : EnvValid c6iMetalLayout e)
    (h : FlowCert.SubmitResume w e FlowCert.rxSqBytes r 0x209134 x)
    (prior : BeforePost e sig b i x) (ax : x.cpu.GPR[0].setWidth 32 ≠ 0)
    (reply : FlowCert.SqReply 8 0x1044 m) (copy : FlowCert.QueueCopy 8 m x.cpu.external)
    (events : NicBar.EventState 0 false x) :
    Resume.PlanCost e sig (Admin.CommandStep w e sig) 545 i x (fun j y =>
      RssCall w e sig b r i x j y ∧ NicBar.ControlRun 0 false e sig i x j y ∧
      y.nic.dev.ctrl.credits = x.nic.dev.ctrl.credits) := by
  have start := StringStep.submitRx (i := i) (sig := sig) he h.ready h.pc h.r14 h.bx ax h.reads
    (reply.stack copy (by decide))
  apply (start.history.map (Q := Admin.CommandStep w e sig)
    (fun _ _ _ _ _ g => .guarded g)).bind (m := 4*128+19)
  rintro k z ⟨left,_,step,route⟩
  obtain ⟨middle,kept⟩ := prior.guarded (w := w) (left.map fun _ _ _ _ _ p => p.1)
  have rss := route.rssControl (i := k) (sig := sig) he middle.noBuffers h.sp h.bp h.saved
  apply (rss.history.map (Q := Admin.CommandStep w e sig)
    (fun _ _ _ _ _ g => ⟨⟨.inr (.inl g.1.1),g.2⟩,by
      obtain ⟨u,bus,bar⟩ := g.1.1.1.retiredBar
      exact .quiet g.1.1.1.live.quiet.2.2 ⟨_,bus.ram,bar⟩⟩)).weaken
  rintro j y ⟨right,_,finish,entry,frame⟩
  have path := right.map (Q := PC.protect (FlowCert.Guarded w e sig))
    fun _ _ _ _ _ g => ⟨g.1.1,g.2⟩
  have quiet := (left.map (Q := NicBar.ControlQuiet e sig)
    fun _ _ _ _ _ q => .ofQuiet q.1.1).trans (right.map fun _ _ _ _ _ q => q.1.2)
  refine ⟨⟨step.trans finish,middle.through path ?_,kept.trans frame,k,z,left,route,path,entry⟩,
    events.through quiet⟩
  intro l a c o q
  obtain ⟨u,bus,bar⟩ := q.1.1.retiredBar
  exact .quiet q.1.1.live.quiet.2.2 ⟨_,bus.ram,bar⟩

end Kernel.Proofs.Direct.NicExec.Queue
