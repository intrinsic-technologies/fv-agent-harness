import Kernel.Proofs.ProcessFilesDomainRmdirBody
import Kernel.Proofs.ProcessFilesDomainClear
import Kernel.Proofs.ProcessFilesReadValue
import Kernel.Proofs.ProcessFileRegularScalar
import Kernel.Proofs.ProcessSwitchBoundary
import Kernel.Proofs.VisitMkdirFramed
import Kernel.Proofs.ProcessDescriptorsPid
import Kernel.Proofs.FamilyForkQueueRow

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry Answer)
open SlotModel.SysSeek (ReadByte)
open SlotModel.FsRun.Paths.Remove (rmdirBodyIndex putRam)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open RunGuardCold.Fresh (finishAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {P : Ram → Prop} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n l m : Nat} {i : Fin 16} {ip r : Addr}

theorem readRecords (read : ∀ {r t}, Frame ReadByte r t → P r → P t) : Framed P := by
  intro r t fr old
  refine read (fr.mono ?_) old
  rintro p (tab | row)
  · exact tab.records
  exact ⟨by omega,by omega⟩

theorem readSaved (read : ∀ {r t}, Frame ReadByte r t → P r → P t) : ReplyFrame P := by
  intro s a b fr prior
  exact read (fr.mono fun _ hp => SlotModel.SysSeek.onReads s hp) prior

variable [Kernel.Proofs.NetworkConfig]

theorem readReply (reply : ReplyFrame P)
    (schedule : AfterAnswer P)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (cov : CoveredPrefix e sig b l) (next : NextUser (traceWith e sig b) j l)
    (old : P (traceWith e sig b j).cpu.external)
    (pos : 0 < m)
    (cert : ∀ {k a}, AtDispatchEntry w e sig b j i ip k a →
      SlotModel.SysTransition.Driver.Framed.Safe.Proof m (view a) (Answer i (view a) r)) :
    P (traceWith e sig b l).cpu.external := by
  obtain ⟨cost,sz,plan⟩ := SlotModel.SysTransition.History.framedPidAnswer call fun src =>
    SlotModel.SysTransition.History.framedAnswerPlan src call.env (cert src)
  have hb := ent.here.boot
  obtain ⟨t,d,lo,hi,_,_,pids,len,_,_,out⟩ :=
    ProcessSwitch.byUser plan (fun step =>
      (SlotModel.SysTransition.Driver.Framed.Prefix.passive (b := b) hb.1 step).1.priv)
        rfl ent.here.covered next.order next.user
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨svc,tables,roles,ch,files,bal,ends,_⟩ :=
    SlotModel.ProcessRun.exec_interval call hb ent.src.user chk ent.src.registered pids
  have post : RunGuardCold.AnswerPost w e sig b j i r cost t d :=
    ⟨pids,len,out.queued,out.conditions,
      ⟨roles,ch,files,bal,ends,tables,out.queued.selected.memory,
        svc.finish (out.queued.counters call),
        ProcessDescriptors.Fixed.pidRegistry call pids ent.src.user.system.fixed⟩,
      svc.registration,SlotModel.SysTransition.History.queuedPeer ent.src.peers out.queued⟩
  have ready := RunGuardCold.refusedReady ent.here ent.src call (by omega) post
  apply schedule ent ready cov next (by omega) hi
  exact reply (i := i) out.queued.frame old

theorem rmdirAccount (read : Framed P) (reply : ReplyFrame P)
    (erase : ∀ {r n : Ram} {v : Nat} {bp : Addr}, 4 ≤ v → v < 256 → P r →
      Direct.FsRecovery.Inode.Effects FsRun.poolWords v (putRam r v) 0x123fef8 bp n →
      n = SlotModel.FsRecovery.Inode.output (putRam r v) 0x123fef8 bp v → P n)
    (schedule : AfterAnswer P) : CallRow P (fun nr => nr = 13) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact readReply reply schedule ent call cov next old
      (m := 201) (r := 0xfffffffffffffff3) (by decide) fun src =>
        SlotModel.FsRun.VisitMkdir.Framed.rmdirDenied src.origin (BitVec.eq_of_toNat_eq nr) cap
  obtain ⟨u,h,front,le,arr⟩ := KeyHandoff.before_user (arrival ent call nr (by decide))
    rfl call.covered (fun tick => tick.2.1) next.order next.user
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arr
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external h.cpu.external :=
    (src.frame.mono fun _ hp => hp.1).trans (RunGuardCold.Fresh.toEntry fresh hd mt)
  have held := reply before old
  obtain ⟨cost,pos,plan⟩ := rmdirBodyIndex read erase held ent.src call pre src hist fresh hd mt
    (allowedEntry ent.src src fresh hd mt cap) rd kc hm
  obtain ⟨cover,actual,_⟩ := front.traced rfl call.covered
  obtain ⟨t,c,bound,hi,_,atT,done,nb,kept⟩ :=
    ProcessSwitch.byUser plan (fun tick => tick.2.strong.1.1.1.kernel) actual cover le next.user
  have start := front.fold (fun t _ => j+1 ≤ t) (Nat.le_refl _)
    (fun _ _ _ _ h _ _ => Nat.le.step h)
  subst c
  exact scalar reply schedule ent call cov next hi
    (finishAt ent.src call pre src hist rd kp dk fresh hd mt done) nb (by omega) kept

theorem rmdirRow (read : ∀ {r t}, Frame ReadByte r t → P r → P t)
    (erase : ∀ {r n : Ram} {v : Nat} {bp : Addr}, 4 ≤ v → v < 256 → P r →
      Direct.FsRecovery.Inode.Effects FsRun.poolWords v (putRam r v) 0x123fef8 bp n →
      n = SlotModel.FsRecovery.Inode.output (putRam r v) 0x123fef8 bp v → P n)
    (schedule : AfterAnswer P) : CallRow P (fun nr => nr = 13) :=
  rmdirAccount (P := P) (readRecords read) (readSaved read) erase schedule

theorem rmdirDomain (answer : AfterAnswer Domain) : CallRow Domain (fun nr => nr = 13) :=
  rmdirRow (P := Domain) (fun fr old => old.read fr) Domain.rmdir answer

end Kernel.Proofs.Direct.ProcessFiles.Regular
