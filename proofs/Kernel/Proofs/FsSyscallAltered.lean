import Kernel.Proofs.RunGuardAnswerChannels
import Kernel.Proofs.RunGuardAnswerPick
import Kernel.Proofs.FsSyscallAvoidFollow
import Kernel.Proofs.SysTransitionPidGuard
import Kernel.Proofs.KeyHandoffInteriorScheduler
import Kernel.Proofs.RunServiceGuarded
import Kernel.Proofs.SlotModelHistorySchedule
import Kernel.Proofs.FlowCertAssemblyPeerState

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Altered
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer slotNum)
open SlotModel.FaultDispatch.RolesCut (ScanRole span_le through)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

structure Step (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (a c : PlatformState) (o : StepObs) : Prop where
  kernel : SlotModel.KernelChecked w e sig k a c o
  control : RunControl a
  mxcsr : c.cpu.MXCSR = a.cpu.MXCSR
  flag : ∀ u v, (MacLog.flagAddr u,v) ∉ storesAt e (raiseSignal (sig k) a)
  roles : ScanRole a c
  skip : Registry.PC.skip a

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {j k l n t cost : Nat} {i : Fin 16} {ip r : Addr} {o : StepObs}
  {P : Addr → Prop}

theorem Step.ofAvoid (h : Registry.PC.Avoid.Step P w e sig t a c o)
    (roles : ∀ p, ProcessRun.RoleBytes p → P p) : Step w e sig t a c o :=
  ⟨h.1.kernel,h.1.control,h.1.mxcsr,(RunMac.Skip.ofWindows h.1.safe).flag,
    .inl (h.1.frame.mono roles),h.2⟩

theorem Step.ofHistory (h : SlotModel.SysTransition.History.Step w e sig t a c o) :
    Step w e sig t a c o :=
  ⟨h.request.kernel,h.control,h.mxcsr,h.request.beforeStore.skip.flag,
    .inl (h.request.guards.mono fun _ hp => .inr hp),h.skip⟩

theorem Step.guarded (s : Step w e sig t a c o) (hw : valid w) :
    RunService.GuardedCpu w e sig t a c o :=
  ⟨.kernel s.kernel,.kernel hw s.kernel,s.kernel.replays,s.flag⟩

theorem Step.checked (s : Step w e sig t a c o) : CheckedTick w e sig b t a c o :=
  ⟨SlotModel.SysTransition.DispatchStep.tick (Or.inr s.kernel) s.control,
    KeyHandoff.GuardCheck.dispatch (Or.inr s.kernel)⟩

theorem Step.conditions (path : Span e sig (Step w e sig) k a l c)
    (old : UserRun.Conditions w sig k a) (ready : SlotModel.Ready w e c) (kernel : SlotModel.KernelState c) :
    UserRun.Conditions w sig l c := by
  have steps := path.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ h => h.kernel
  have mx : c.cpu.MXCSR = a.cpu.MXCSR :=
    path.fold (fun _ z => z.cpu.MXCSR = a.cpu.MXCSR) rfl
      fun _ _ _ _ prev _ h => h.mxcsr.trans prev
  refine ⟨⟨ready.present,ready.precise⟩,⟨?_,?_,?_⟩,old.prior.block steps,
    (UserRun.TableFrame.block steps).gdt old.gdt⟩
  · rw [kernel.ss]; rfl
  · rw [kernel.ss]; rfl
  · rw [mx]; exact old.mxcsr

theorem Step.rolesAlong (path : Span e sig (Step w e sig) k a l c)
    (state : traceWith e sig b k = a) (cov : CoveredPrefix e sig b k)
    (roles : ProcessRun.Roles (traceWith e sig b) k) : ProcessRun.Roles (traceWith e sig b) l := by
  obtain ⟨_,_,steps⟩ := path.traced state cov
  exact through (span_le path)
    (fun u lo hi old => ⟨(steps u lo hi).roles.step old,(steps u lo hi).skip⟩) roles

structure Post (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip r : Addr) (cost l : Nat)
    (d : PlatformState) : Prop where
  route : ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧ Span e sig (Step w e sig) k a l d
  long : j+1+cost ≤ l
  answer : ScheduledAnswer w e (traceWith e sig b) j i r d
  runnable : ProcessRun.field d i ProcessRun.lm.procStateOff = 1
  current : ramReadU32 d.cpu.external ProcessRun.lm.currentSlotAddr = i.val.toUInt32
  channels : ∃ owner, FsRun.Channels (traceWith e sig b) l owner
  tables : FsRun.RuntimeTables w d.cpu.external
  driver : Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external d.cpu.external
  peers : PeerState i d
  fixed : ProcessDescriptors.Fixed Kernel.Proofs.selectedKernel (traceWith e sig b) l

structure Pick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j n : Nat) (i : Fin 16) (ip r : Addr) (cost l : Nat)
    (d : PlatformState) : Prop where
  entry : Here w e sig b (j+1) (traceWith e sig b (j+1))
  caller : LaterUser w e sig b j (traceWith e sig b j) i
  checked : UserRun.Checked w e sig b j (traceWith e sig b j) i
  call : IssuedCall w e sig b j i n ip
  post : Post w e sig b j i ip r cost l d

theorem Pick.ticks (p : Pick w e sig b j n i ip r cost l d) :
    Span e sig (CheckedTick w e sig b) (j+1) (traceWith e sig b (j+1)) l d := by
  obtain ⟨_,_,pre,_,body⟩ := p.post.route
  exact (pre.map (Q := CheckedTick w e sig b)
    fun _ _ _ _ _ hit => ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩).trans
    (body.map fun _ _ _ _ _ s => s.checked)

theorem Pick.commons (p : Pick w e sig b j n i ip r cost l d) :
    Commons w e sig b l d ∧ RunService.Registration e sig b l d := by
  obtain ⟨k,a,pre,ent,body⟩ := p.post.route
  have hb := p.entry.boot
  have src := p.caller.user
  obtain ⟨dev,regs⟩ := src.system.device.covered hb p.checked p.call.covered p.caller.registered
  obtain ⟨owner,ch⟩ := src.system.channels
  obtain ⟨rolesK,_⟩ := p.call.pidRegistry pre ch
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ s => s.guarded hb.1).trans
    (body.map fun _ _ _ _ _ s => s.guarded hb.1)
  have svc := dev.guardedInterval hb p.call.covered guarded regs
  have tablesK := pre.fold (fun _ x => UserRun.TableFrame b x) (p.call.callerTables src)
    (fun _ _ _ _ prev _ s => prev.trans s.dispatch.descriptors)
  have steps := body.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ h => h.kernel
  exact ⟨⟨Step.rolesAlong body ent.state ent.covered rolesK,p.post.channels,p.post.tables.files,
    p.post.tables.balanced,p.post.tables.ends,tablesK.trans (UserRun.TableFrame.block steps),
    p.post.answer.selected.memory,svc.finish (p.post.driver.mono fun _ hp => .inl hp),
    p.post.fixed⟩,svc.registration⟩

theorem Pick.ready {R : PlatformState → Prop}
    (p : Pick w e sig b j n i ip r cost l d) (positive : 0 < cost) (res : R d) :
    AnswerReady w e sig b R i r l d := by
  obtain ⟨common,reg⟩ := p.commons
  obtain ⟨k,a,_,ent,body⟩ := p.post.route
  have q := p.post
  have len := q.long
  refine ⟨⟨j+1,_,cost,p.entry,positive,p.ticks,q.long⟩,
    ⟨j,by omega,p.caller.user.cpu.ready.slot.user.cpl⟩,q.answer.answer.toAtSchedule,
    ⟨_,q.answer.answer.words⟩,?_,?_,q.answer.selected,q.answer.data,
    Step.conditions body ent.conditions q.answer.selected.ready q.answer.selected.kernel,
    common,reg,q.peers,res⟩
  · rw [SlotModel.Schedule.current,SlotModel.SysTransition.current_load,q.current]
    exact (by decide +kernel : ∀ v : Fin 16,
      v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i
  · exact (ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec q.runnable)

end Kernel.Proofs.Direct.RunGuardCold.Altered
