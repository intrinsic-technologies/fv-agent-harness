import Kernel.Proofs.RunGuardFreshKeep
import Kernel.Proofs.FsSyscallAltered
import Kernel.Proofs.RunGuardFreshTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Direct
open Direct.SlotModel
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {l : Nat}

theorem replyPlan (he : EnvValid c6iMetalLayout e)
    (rep : SysTransition.Reply i (view c)) (top : memLoad (view c).ram 0x123ff48 64 = 0x2070b2)
    (ready : memLoad (view c).ram (SysTransition.stateCell i) 32 = 1)
    (value : (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock) (rd : Ready w e c) (kc : KernelState c) :
    Resume.PlanCost e sig (RunGuardCold.Fresh.Tick w e sig b) 14 l c (fun l' d =>
      Span e sig (Registry.PC.Avoid.Step HistKept w e sig) l c l' d ∧ l + 14 ≤ l' ∧
      SlotModel.Ready w e d ∧ SlotModel.KernelState d ∧ SlotModel.Kept c d ∧ SlotModel.DataKept c d ∧
      ∃ t, SysTransition.AtSchedule t ∧
        t.ram = memStore (view c).ram (SysTransition.raxCell i) (view c).regs[0] ∧
        Matches t (view d)) := by
  apply ((Registry.PC.Avoid.follow (sig := sig) (i := l) SysTransition.History.protectedInput
    (kernelHandler he) rd kc (SlotModel.FsRun.Fcntl.Quiet.liftH
      (SysTransition.History.Safe.Reply.nonblocking rep top ready value)) (.refl _)).history.map
      (Q := RunGuardCold.Fresh.Tick w e sig b) fun _ _ _ _ _ s => .inr (.inl s)).weaken
  rintro l' d ⟨reply,lo,rd',kc',kp,dk,_,t,⟨atS,tram⟩,mt⟩
  exact ⟨reply,lo,rd',kc',kp,dk,t,atS,tram,mt⟩

end Kernel.Proofs.Direct.RunGuardCold.Fresh

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry ScheduledAnswer slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip r : Addr}

structure Post (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip r : Addr) (cost l : Nat)
    (d : PlatformState) : Prop where
  route : ∃ k a, Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧ Span e sig (Tick w e sig b) k a l d ∧
    UserRun.TableFrame a d
  long : j+1+cost ≤ l
  answer : ScheduledAnswer w e (traceWith e sig b) j i r d
  runnable : ProcessRun.field d i ProcessRun.lm.procStateOff = 1
  current : ramReadU32 d.cpu.external ProcessRun.lm.currentSlotAddr = i.val.toUInt32
  channels : ∃ owner, FsRun.Channels (traceWith e sig b) l owner
  tables : FsRun.RuntimeTables w d.cpu.external
  conditions : UserRun.Conditions w sig l d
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
  obtain ⟨_,_,pre,_,body,_⟩ := p.post.route
  exact (pre.map (Q := CheckedTick w e sig b)
    fun _ _ _ _ _ hit => ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩).trans
    (body.map fun _ _ _ _ _ s => (s.park p.entry.boot.1).1)

theorem Pick.commons (p : Pick w e sig b j n i ip r cost l d) :
    Commons w e sig b l d ∧ RunService.Registration e sig b l d := by
  obtain ⟨k,a,pre,ent,body,desc⟩ := p.post.route
  have hb := p.entry.boot
  have src := p.caller.user
  obtain ⟨dev,regs⟩ := src.system.device.covered hb p.checked p.call.covered p.caller.registered
  obtain ⟨owner,ch⟩ := src.system.channels
  obtain ⟨rolesK,_⟩ := p.call.pidRegistry pre ch
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ s => s.guarded hb.1).trans
    (body.map fun _ _ _ _ _ s => (s.park hb.1).2.2.2.2.1)
  have svc := dev.guardedInterval hb p.call.covered guarded regs
  have tablesK := pre.fold (fun _ x => UserRun.TableFrame b x) (p.call.callerTables src)
    (fun _ _ _ _ prev _ s => prev.trans s.dispatch.descriptors)
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles body ent.state ent.covered
    (fun hit _ => ⟨(hit.park hb.1).2.2.1,(hit.park hb.1).2.2.2.1⟩) rolesK
  exact ⟨⟨roles,p.post.channels,p.post.tables.files,p.post.tables.balanced,p.post.tables.ends,
    tablesK.trans desc,p.post.answer.selected.memory,
    svc.finish (p.post.driver.mono fun _ hp => .inl hp),p.post.fixed⟩,svc.registration⟩

theorem Pick.ready {R : PlatformState → Prop}
    (p : Pick w e sig b j n i ip r cost l d) (positive : 0 < cost) (res : R d) :
    AnswerReady w e sig b R i r l d := by
  obtain ⟨common,reg⟩ := p.commons
  have q := p.post
  have len := q.long
  refine ⟨⟨j+1,_,cost,p.entry,positive,p.ticks,q.long⟩,
    ⟨j,by omega,p.caller.user.cpu.ready.slot.user.cpl⟩,q.answer.answer.toAtSchedule,
    ⟨_,q.answer.answer.words⟩,?_,?_,q.answer.selected,q.answer.data,q.conditions,
    common,reg,q.peers,res⟩
  · rw [SlotModel.Schedule.current,SlotModel.SysTransition.current_load,q.current]
    exact (by decide +kernel : ∀ v : Fin 16,
      v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i
  · exact (ProcessRun.field_load d i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec q.runnable)

end Kernel.Proofs.Direct.RunGuardCold.Fresh
