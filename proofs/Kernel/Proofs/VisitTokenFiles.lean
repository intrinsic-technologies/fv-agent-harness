import Kernel.Proofs.VisitTokenPlan
import Kernel.Proofs.ProcessFilesToken
import Kernel.Proofs.ProcessSwitchImageNetTime
import Kernel.Proofs.ProcessOutsideFileTick
import Kernel.Proofs.HighCopyPool
import Kernel.Proofs.FsRecoverySliceFrames
import Kernel.Proofs.ProcessRunKillFamily

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Token
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall OutsideCall CodeCheck StoresAvoid trap_bar)
open RunGuardCold.Fresh (FreshKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {j k l n : Nat} {o : StepObs} {ip : Addr}

/-- All user stores are in slot zero, disjoint from the RAM file system's pool. -/
private theorem poolFrame (hw : valid w)
    (hit : SlotModel.RandomRow.CallTick 0 w e sig b k a c o) :
    Frame c6iMetalLayout.ramfsPool.contains a.cpu.external c.cpu.external := by
  rcases hit with (pre | reply) | ⟨⟨body,_⟩,_⟩
  · have pid : SlotModel.SysTransition.PidStep w e sig k a c o := .inl pre.1.1
    exact dispatchPool hw pid.dispatch
  · exact (SlotModel.ClockRow.checkedOutside reply.1.1.1.request.kernel).mono
      fun _ hp => poolOutside hw hp
  have sec := (CodeCheck.control body.1).1
  have miss : StoresAvoid c6iMetalLayout.ramfsPool.contains e sig k a := by
    intro p v mem hp
    have outer := poolOutside hw hp
    have write := sec.journal mem outer.2 outer.1.1
    have lo := Nat.le_trans (c6iMetalLayout_slotBounds 0).1 write.1
    have hi : p.toNat < 47 * 2^30 := hp.2
    exact (Nat.not_lt_of_ge lo) hi
  obtain ⟨_,ret,fr⟩ := RunService.cpu_frame sec.replays miss
  exact fr.trans (device_frame_on sec.edge ret sec.dma (trap_bar sec)
    (Direct.HighCopy.PoolBacked.off_nic hw))

private theorem fileTick (hw : valid w) (edge : Edge e sig k a c o)
    (hit : ProcessOutside.WithMetadata (SlotModel.RandomRow.CallTick 0 w e sig b) k a c o) :
    Tick k a c o := by
  have image := ProcessSwitch.ImageNet.randomTick hw edge hit.1
  refine ⟨image.priv,image.files,image.tables,image.slot,?_,poolFrame hw hit.1⟩
  exact fun p hp => (ProcessOutside.tableSplit hp).elim (hit.2 p) (image.files p)

/-- The reply preserves the caller's low process fields. The rest of the records
    consist of open-file entries, pipe storage and file metadata. -/
private theorem replyRecords (call : IssuedCall w e sig b j 0 n ip)
    (path : Span e sig Tick (j+1) (traceWith e sig b (j+1)) l c)
    (keep : Frame (FreshKeep 0) (traceWith e sig b j).cpu.external c.cpu.external) :
    Frame (fun p => FsRun.Records p ∧ OutsideCall 0 p)
      (traceWith e sig b j).cpu.external c.cpu.external := by
  rintro p ⟨record,away⟩
  by_cases low : p.toNat < 0x211d60
  · exact keep p ⟨record.input,away,.inl low⟩
  refine path.fold (fun _ x => peek x.cpu.external p = peek (traceWith e sig b j).cpu.external p)
    (call.call.frame p record.input) ?_
  intro _ _ _ _ prev _ step
  by_cases inside : p.toNat < 0x222ae0
  · exact (step.files p (.inr ⟨Nat.le_of_not_lt low,inside⟩)).trans prev
  exact (step.records p (.inl (.inr ⟨Nat.le_of_not_lt inside,record.2⟩))).trans prev

theorem plan : Plan := by
  intro w e sig b j n ip entry call nr svc
  obtain ⟨m,_,path⟩ :=
    SlotModel.TokenRow.tokenTypedLocal (ProcessSwitch.handlerEntry entry) call nr svc
  refine ⟨m,((path.map (Q := Tick) fun _ _ _ _ edge hit =>
    fileTick entry.here.boot.1 edge hit).history).weaken ?_⟩
  rintro l c ⟨steps,_,r,_,pos,pick,res,keep,_⟩
  have records := replyRecords call steps keep
  refine ⟨⟨r,pick.ready pos res⟩,?_,records,fun _ ne => FreshKeep.held keep ne,FreshKeep.fx keep⟩
  exact records.mono fun _ hp =>
    ⟨SlotModel.FsRecovery.Slice.role_records hp,(SlotModel.ProcessKill.role_call 0 hp).1.1⟩

end Kernel.Proofs.Direct.ProcessFiles.Token
