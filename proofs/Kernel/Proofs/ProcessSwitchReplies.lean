import Kernel.Proofs.ProcessSwitchRows
import Kernel.Proofs.VisitFcntlQueue
import Kernel.Proofs.VisitDupQueue
import Kernel.Proofs.VisitCloseQueue
import Kernel.Proofs.VisitSeekQueue
import Kernel.Proofs.VisitRandomQueue
import Kernel.Proofs.VisitClockQueue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant ordinaryCallPlan debugProtection)
open SlotModel.SysTransition (IssuedCall ScheduledAnswer)
open SlotModel.Schedule (HeldBytes)
open RunGuardCold (AnswerReady)
open RunGuardCold.Fresh (FreshKeep)
open Assembly.Slice (UserResources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 560000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b d : PlatformState} {j k l n : Nat} {i : Fin 16} {ip r : Addr}

theorem handlerEntry (entry : PhysicalEntry LiveQueueVisits w e sig b j i) :
    PhysicalEntry VisitInvariant w e sig b j i :=
  (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
    entry).backedVisit.forgetBacking

theorem scheduledCut (call : IssuedCall w e sig b j i n ip)
    (ready : AnswerReady w e sig b (UserResources w) i r k d)
    (ans : ScheduledAnswer w e (traceWith e sig b) j i r d)
    (held : ∀ v, v ≠ i → Frame (HeldBytes v) (traceWith e sig b j).cpu.external d.cpu.external)
    (lo : j < k) (hi : k ≤ l) : CallCut w e sig b j i ip l :=
  ⟨k,d,lo,hi,fun v ne _ => (held v ne).mono fun _ hp => hp.held,
    .inr ⟨r,ready,call.start,ans.answer.words,ans.pid i,ready.runnable,ready.peers.mode⟩⟩

theorem closeCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 5)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  obtain ⟨_,_,path⟩ := SlotModel.FsRecovery.SysClose.Replay.closeTyped call entry.src nr
  have phys := ordinaryCallPlan (handlerEntry entry) (debugProtection entry.here.boot) path fun s => s
  obtain ⟨t,d,jt,tl,_,_,k,a,pre,body,len,run⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨r,post⟩ := run.post call entry.src pre body len nr
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d :=
    ⟨entry.here,entry.src,chk,call,post⟩
  have ready := pk.ready (by decide) (run.resources call entry.src pre body post.tables)
  exact scheduledCut call ready post.answer (fun _ ne => run.held ne) (by omega) tl

theorem seekCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 6)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  obtain ⟨_,_,path⟩ := SlotModel.SysSeek.Replay.seekTyped call entry.src nr
  have phys := ordinaryCallPlan (handlerEntry entry) (debugProtection entry.here.boot) path fun s => s
  obtain ⟨t,d,jt,tl,_,_,k,a,pre,body,len,run⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨r,post⟩ := run.post call entry.src pre body len
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d :=
    ⟨entry.here,entry.src,chk,call,post⟩
  have ready := pk.ready (by decide) (run.resources call entry.src pre body post.tables)
  exact scheduledCut call ready post.answer (fun _ ne => run.held ne) (by omega) tl

theorem dupCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 28)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨_,_,path⟩ := SlotModel.FsRun.Dup2.Reap.dup2Typed entry.here entry.src chk call nr
  have phys := ordinaryCallPlan (handlerEntry entry) (debugProtection entry.here.boot) path fun s => s.2
  obtain ⟨t,d,jt,tl,_,_,r,pk,res,kept⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  have ready := pk.ready (R := UserResources w) (by decide) res
  exact scheduledCut call ready pk.post.answer (fun _ ne => SlotModel.FsRun.Dup2.Dup2Keep.held kept ne)
    (by omega) tl

theorem fcntlCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 29)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  have visit := handlerEntry entry
  obtain ⟨_,_,path⟩ := NetRun.DenialVisit.FcntlRow.fcntlTypedKeep visit call nr
  have phys := ordinaryCallPlan visit (debugProtection entry.here.boot) path fun s => s
  obtain ⟨t,d,jt,tl,_,_,⟨r,post,res,_,held⟩,_⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  have chk := (visit.log.user visit.src.user.cpu.ready.slot.user.cpl).1
  have pk : RunGuardCold.Altered.Pick w e sig b j n i ip r 1 t d :=
    ⟨visit.here,visit.src,chk,call,post⟩
  exact scheduledCut call (pk.ready (by decide) res) post.answer held (by omega) tl

theorem clockCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 32)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  have visit := handlerEntry entry
  obtain ⟨_,_,path⟩ := SlotModel.ClockRow.clockTyped visit call nr
  have phys := SlotModel.ClockRow.liftCall visit call nr path
  obtain ⟨_,_,jt,tl,_,_,_,_,pos,pk,res,keep,_⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  exact scheduledCut call (pk.ready pos res) pk.post.answer
    (fun _ ne => FreshKeep.held keep ne) (by omega) tl

theorem randomCut (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (nr : regRax (traceWith e sig b j).cpu = 33)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    CallCut w e sig b j i ip l := by
  have visit := handlerEntry entry
  obtain ⟨_,_,path⟩ := SlotModel.RandomRow.randomTypedLocal visit call nr
  have phys := SlotModel.RandomRow.liftCall visit call nr path
  obtain ⟨_,_,jt,tl,_,_,_,_,pos,pk,res,keep,_⟩ :=
    byUser phys (fun s => s.priv) rfl entry.here.covered lt user
  exact scheduledCut call (pk.ready pos res) pk.post.answer
    (fun _ ne => FreshKeep.held keep ne) (by omega) tl

end Kernel.Proofs.Direct.ProcessSwitch
