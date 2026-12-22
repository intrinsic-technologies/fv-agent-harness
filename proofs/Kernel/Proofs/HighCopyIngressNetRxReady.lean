import Kernel.Proofs.HighCopyIngressNetRxAnswerTick
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.SlotModel.SysTransition
open Direct.Schedule (OutsideTF)
open Direct.NetRun.DenialVisit (PhysicalEntry VisitInvariant)
open Direct.Assembly.Slice (UserResources CheckedTick AnswerStop)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {j k l n h : Nat} {o : StepObs}
  {pkt : RxCompletion} {live : List RxCompletion} {ip va cap : Addr} {m : Ram}

theorem RxCopyTick.files (tick : RxCopyTick w e sig b j h pkt live va cap m k a c o) :
    Frame Registry.PC.Journal.kept a.cpu.external c.cpu.external := by
  have step := tick.visit.1
  obtain ⟨hw,dma,bar⟩ := step.trace.config
  intro p hp
  have bound : 0x20d210 ≤ p.toNat ∧ p.toNat < 0x222ae0 := by
    rcases hp with role | file
    · obtain ⟨v,win⟩ := role
      unfold Window at win
      have := v.isLt
      omega
    · exact Registry.file_bounds file
  apply step.trace.trace.replays.unchangedRead step.trace.trace.edge dma bar
  · intro hit
    exact SlotModel.Workspace.device hw hit (.inl (by omega))
  · apply MacLog.select.empty.mpr
    intro v hit
    have wr := step.trace.journal hit (by unfold StackOnly.Workspace; omega)
      (by rw [InterruptFrame.inside]; omega)
    obtain ⟨_,_,access,_⟩ := wr
    have := UserState.slot_high (userByteAddress_in_slot access)
    omega

theorem RxRestExit.resources (out : RxRestExit w e sig b j ip l d)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (path : Span e sig (RxRestTick w e sig b j) (j+1) (traceWith e sig b (j+1)) l d)
    (tables : Direct.FsRun.RuntimeTables w d.cpu.external) : UserResources w d := by
  have src := ent.src.resources
  have back := path.fold (fun _ z => Direct.HighCert.Backing
    (traceWith e sig b j).cpu.external z.cpu.external) (BootLayout.issuedPresent call.call)
    (fun _ _ _ _ prev edge s => fun q hp =>
      (RxCallTick.device ent.here.boot.1 edge s.1.tick).2 q (prev q hp))
  have layout : Frame DwordCompare.Write.layoutByte (traceWith e sig b j).cpu.external
      d.cpu.external := by
    apply out.frame.mono
    intro p hp
    refine rxRecord hp.records ?_
    have bounds := hp.bounds
    unfold OutsideCall OutsideTF Window
    rw [tf0]
    omega
  exact src.keep tables ⟨src.io.keep layout (fun p _ => back p),fun p hp => back p (src.dma p hp)⟩
    (out.frame.mono fun _ hp => rxRecord hp.records (hp.call 0))

theorem RxRestExit.ready (out : RxRestExit w e sig b j ip l d)
    (ent : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip)
    (path : Span e sig (RxRestTick w e sig b j) (j+1) (traceWith e sig b (j+1)) l d)
    (sched : Span e sig (RxAnswerTick sig) (j+1) (traceWith e sig b (j+1)) l d)
    (len : j+1+1 ≤ l) : AnswerStop w e sig b j 0 l d := by
  obtain ⟨r,sa⟩ := out.answer
  have tables := rxTables (a := traceWith e sig b j) (d := d)
    ent.src.resources.tables out.frame sa.answer.words
  obtain ⟨owner,ch⟩ := ent.src.user.system.channels
  obtain ⟨roles1,ch1⟩ := call.pidRegistry (.zero _ _) ch
  have fix1 := ProcessDescriptors.Fixed.pidRegistry call (.zero _ _) ent.src.user.system.fixed
  have seen := ent.src.user.cpu.ready.slot.user.cpl
  have start : Registry.ChannelState (traceWith e sig b) (j+1) owner :=
    ⟨⟨j,by omega,seen⟩,roles1,ch1⟩
  have all := sched.map (Q := RunGuardCold.AnswerChannels.Fixed) fun _ _ _ _ _ s => s.files
  have registry := RunGuardCold.AnswerChannels.throughSweep start rfl call.covered
    (RunGuardCold.AnswerChannels.Fixed.pass (U := FsRecovery.Close.UsedAt d.cpu.external) all)
    (RunGuardCold.AnswerChannels.Fixed.retains all) tables
  have fixL := fix1.files_span ⟨j,by omega,seen⟩ rfl call.covered all fun hit => hit.2.2
  have full := sched.fold (fun _ z => UserRun.TableFrame b z) (call.callerTables ent.src.user)
    (fun _ _ _ _ old _ s => old.trans s.tables)
  have common : Assembly.Commons w e sig b l d :=
    ⟨registry.roles,⟨owner,registry.channels⟩,tables.files,tables.balanced,tables.ends,
      full,sa.selected.memory,out.device,fixL⟩
  have ticks := path.map (Q := CheckedTick w e sig b) fun _ _ _ _ _ s => s.2.1
  refine ⟨r,⟨j+1,_,1,ent.here,by decide,ticks,len⟩,⟨j,by omega,seen⟩,
    sa.answer.toAtSchedule,⟨_,sa.answer.words⟩,?_,out.state.run,sa.selected,sa.data,
    rxAnswerConditions sched call.call.conditions sa.selected,common,out.registered,
    OutsideS.peers rxApart ent.src.peers out.frame,out.resources ent call path tables⟩
  have cur := (SysTransition.same_current sa.answer.guards).trans call.start.origin.current
  rw [Schedule.current,SysTransition.current_load]
  exact congrArg UInt32.toBitVec cur

end Kernel.Proofs.Direct.SlotModel.NetRow
