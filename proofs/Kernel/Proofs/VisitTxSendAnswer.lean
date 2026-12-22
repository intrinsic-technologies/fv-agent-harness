import Kernel.Proofs.VisitTxSendReply
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.NetRun.DenialVisit
open Direct.SlotModel.SysTransition
open Direct.SlotModel.ProcessRun (fdBytes same_entry)
open Direct.Schedule (OutsideTF)
open Direct.Assembly.Slice (UserResources CheckedTick AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a d : PlatformState} {j l n : Nat} {ip p r : Addr} {x : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem runtimeTables (old : Direct.FsRun.RuntimeTables w a.cpu.external)
    (keep : Frame Keep a.cpu.external d.cpu.external)
    (words : AnswerWords 0 x r d.cpu.external) : Direct.FsRun.RuntimeTables w d.cpu.external := by
  refine old.fields (keep.mono fun _ hp =>
    keepRecord (Direct.FsRun.TableBytes.records hp) (table_keep hp).2.1) ?_
  intro q lo hi hq
  by_cases win : 0x20d410 ≤ q.toNat ∧ q.toNat < 0x20d4c0
  · exact answer_present words win.1 win.2
  have kept : Keep q := by
    refine keepRecord ⟨by omega,by omega⟩ ?_
    unfold OutsideCall OutsideTF Window
    rw [tf0]
    omega
  rw [keep q kept]
  exact hq

theorem Answered.resources (out : Answered w e sig b j l d)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l d)
    (tables : Direct.FsRun.RuntimeTables w d.cpu.external) : UserResources w d := by
  have src := ent.src.resources
  have back : Direct.HighCert.Backing (traceWith e sig b j).cpu.external d.cpu.external :=
    fun q hp => physicalBacking path q (BootLayout.issuedPresent call.call q hp)
  have layout : Frame DwordCompare.Write.layoutByte (traceWith e sig b j).cpu.external
      d.cpu.external := by
    apply out.frame.mono
    intro q hp
    refine keepRecord hp.records ?_
    have bounds := hp.bounds
    unfold OutsideCall OutsideTF Window
    rw [tf0]
    omega
  exact src.keep tables ⟨src.io.keep layout (fun q _ => back q),fun q hp => back q (src.dma q hp)⟩
    (out.frame.mono fun _ hp => keepRecord hp.records (hp.call 0))

theorem Answered.stop (out : Answered w e sig b j l d)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l d)
    (len : j+1+1 ≤ l) : AnswerStop w e sig b j 0 l d := by
  obtain ⟨r,sa⟩ := out.answer
  have tables := runtimeTables (a := traceWith e sig b j) (d := d)
    ent.src.resources.tables out.frame sa.answer.words
  obtain ⟨owner,ch⟩ := ent.src.user.system.channels
  obtain ⟨roles1,ch1⟩ := call.pidRegistry (.zero _ _) ch
  have fix1 := ProcessDescriptors.Fixed.pidRegistry call (.zero _ _) ent.src.user.system.fixed
  have seen := ent.src.user.cpu.ready.slot.user.cpl
  have start : Registry.ChannelState (traceWith e sig b) (j+1) owner :=
    ⟨⟨j,by omega,seen⟩,roles1,ch1⟩
  have sched := out.cur.answer
  have all := sched.map (Q := RunGuardCold.AnswerChannels.Fixed) fun _ _ _ _ _ s => s.files
  have registry := RunGuardCold.AnswerChannels.throughSweep start rfl call.covered
    (RunGuardCold.AnswerChannels.Fixed.pass (U := FsRecovery.Close.UsedAt d.cpu.external) all)
    (RunGuardCold.AnswerChannels.Fixed.retains all) tables
  have fixL := fix1.files_span ⟨j,by omega,seen⟩ rfl call.covered all fun hit => hit.2.2
  have full := sched.fold (fun _ z => UserRun.TableFrame b z) (call.callerTables ent.src.user)
    (fun _ _ _ _ old _ s => old.trans s.tables)
  have common : Assembly.Commons w e sig b l d :=
    ⟨registry.roles,⟨owner,registry.channels⟩,tables.files,tables.balanced,tables.ends,
      full,sa.selected.memory,out.cur.device,fixL⟩
  have ticks := path.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ s => s.transport.1.1.1
  refine ⟨r,⟨j+1,_,1,ent.here,by decide,ticks,len⟩,⟨j,by omega,seen⟩,
    sa.answer.toAtSchedule,⟨_,sa.answer.words⟩,?_,out.cur.live.run,sa.selected,sa.data,
    rxAnswerConditions sched call.call.conditions sa.selected,common,out.cur.reg,
    OutsideS.peers apart ent.src.peers out.frame,out.resources ent call path tables⟩
  have cur := (SysTransition.same_current sa.answer.guards).trans call.start.origin.current
  rw [Schedule.current,SysTransition.current_load]
  exact congrArg UInt32.toBitVec cur

omit [Kernel.Proofs.NetworkConfig] in
theorem keepConfig (hp : RxConfig p) : Keep p := by
  refine ⟨rxConfigInput p hp,?_,fun bad => bad (.inr (.inr hp))⟩
  unfold RxConfig Window at hp
  unfold OutsideCall OutsideTF Window
  rw [tf0]
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem keepFds {v : Fin 16} (hp : fdBytes v p) : Keep p := by
  have := v.isLt
  unfold fdBytes Window at hp
  refine keepRecord ⟨by omega,by omega⟩ ?_
  unfold OutsideCall OutsideTF Window
  rw [tf0]
  omega

theorem Answered.park (out : Answered w e sig b j l d)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (path : Span e sig (PhysicalTick VisitInvariant w e sig b) (j+1) (traceWith e sig b (j+1)) l d) :
    RunGuardCold.ParkLocal (traceWith e sig b) l d := by
  obtain ⟨_,ans⟩ := out.answer
  have roles : Frame Direct.ProcessRun.RoleBytes (traceWith e sig b j).cpu.external d.cpu.external :=
    out.frame.mono fun _ hp => keepGuards (.inr hp)
  have filter : Frame RxConfig (traceWith e sig b j).cpu.external d.cpu.external :=
    out.frame.mono fun _ hp => keepConfig hp
  apply ent.localOf path ans.selected.ready.core.priv ⟨filter,fun up off => up (out.down off),?_⟩
    (fun h => h.frame roles)
  · intro wait
    have two : Schedule.stateWord d.cpu.external 0 = 2 :=
      (Direct.ProcessRun.field_load d 0 (off := 688) (by decide)).trans (congrArg UInt32.toBitVec wait)
    exact ((by decide : (1 : BitVec 32) ≠ 2) (out.cur.live.run.symm.trans two)).elim
  · intro before v dead f
    have fds : Frame (fdBytes v) (traceWith e sig b j).cpu.external d.cpu.external :=
      out.frame.mono fun _ hp => keepFds hp
    rw [← FsRecovery.entry_number,same_entry fds f,FsRecovery.entry_number]
    exact before v (by rw [← (Kill.role_words roles v).1]; exact dead) f

theorem Answered.transfer (out : Answered w e sig b j l d)
    (ent : PhysicalEntry ServiceVisits w e sig b j 0)
    (svc : Transport.service FsRun.lm (traceWith e sig b) j) :
    Transfer (traceWith e sig b) j l := by
  obtain ⟨_,ans⟩ := out.answer
  exact netReplyTransfer ent svc out.cur.live.cut.actual ans fun _ ne => OutsideS.held apart out.frame ne

end Kernel.Proofs.Direct.SlotModel.NetRow.VisitTx
