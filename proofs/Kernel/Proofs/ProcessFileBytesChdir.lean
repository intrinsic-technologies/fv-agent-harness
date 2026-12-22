import Kernel.Proofs.ProcessFileBytesChdirBody
import Kernel.Proofs.ProcessFileBytesIssued
import Kernel.Proofs.ProcessFileBytesPaths
import Kernel.Proofs.ProcessFilePoolAnswer
import Kernel.Proofs.ProcessOutsideCwdRow
import Kernel.Proofs.ProcessOutRenameResolvePlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000
set_option pp.structureInstances false

copy_replay Kernel.Proofs.FileBytesChdir [
  Kernel.Proofs.Direct.Resume.PlanCost => Kernel.Proofs.Direct.ProcessFilePool.Cost,
  Kernel.Proofs.Direct.Resume.PlanCost.weaken => Kernel.Proofs.Direct.ProcessFilePool.Cost.weaken,
  Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitMkdir.replyLeafF =>
    Kernel.Proofs.Direct.ProcessFilePool.replyPlan
] in Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitChdir.answerLeafFCwd

theorem afterChdir {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n r t : Nat} {i : Fin 16} {ip : Addr}
    (resume : ResumeAnswer) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : RepliedCwd w e sig b j i ip r (traceWith e sig b r))
    (nb : (view (traceWith e sig b r)).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (long : j+1+1 ≤ r) (cov : CoveredPrefix e sig b t)
    (adj : Adjacent (traceWith e sig b) j t) (le : r ≤ t) :
    Backward (traceWith e sig b) r t := by
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have plan :=
    Kernel.Proofs.FileBytesChdir.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitChdir.answerLeafFCwd
      (cost := 1) call.env ent.here ent.src chk call rp long nb
  have atR := cov.mono le
  obtain ⟨m,d,span,bound,_,elapsed,pick,res,peerFrame,_⟩ :=
    KeyHandoff.before_user plan.history.toPrefix rfl atR (fun h => h.1.1.1.kernel.priv.1)
      le adj.later
  obtain ⟨_,actual,steps⟩ := span.traced rfl atR
  have frames : Throughout (traceWith e sig b) r m :=
    fun k lo hi => ⟨(steps k lo hi).2.1,(steps k lo hi).2.2⟩
  have stopped : Stopped w e sig b j i m d :=
    ⟨⟨_,pick.ready (by decide) res⟩,fun _ ne =>
      (FreshKeepCwd.held peerFrame ne).mono fun _ hp => hp.held⟩
  have fs : KernelObjects.Ramfs.RamfsInv FsRun.poolWords (traceWith e sig b m).cpu.external := by
    rw [actual]
    exact res.tables.boot.fs
  exact (frames.backwardOfEnd (by omega) fs).trans
    (resume ent stopped actual cov (by omega) bound adj) bound

theorem chdirRow (resume : ResumeAnswer) : NonWriteRow (fun r => r = 16) := by
  intro w e sig b j i n ip t entry call num cov adj
  change (regRax (traceWith e sig b j).cpu).toNat = 16 at num
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · have nr : regRax (traceWith e sig b j).cpu = 16 := BitVec.eq_of_toNat_eq num
    exact filePlan resume entry cov adj (ProcessOutside.answerWithPeers (r := 0xfffffffffffffff3)
      (cost := 162 + ((9 + 10) + (2 + (4 + 14)))) entry call (by decide)
      (fun o => ProcessOutside.Cwd.Change.closed o nr cap))
  obtain ⟨l,h,_,hl,arrived,jl,actual,before⟩ := KeyHandoff.before_user
    (issuedArrival (num := 16) entry call num (by decide)) rfl call.covered
    (fun hit => hit.2.1) adj.order adj.later
  subst h
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,hm,_,_,fresh,hd,mt⟩ := arrived
  have allowed := SlotModel.FsRun.FamilyFiles.allowedEntry entry.src src fresh hd mt cap
  obtain ⟨_,plan⟩ := Chdir.body ProcessOutside.resolvePrefix entry.src call pre src hist fresh hd mt
    allowed rd kc hm
  obtain ⟨r,c,span,hi,⟨out,nb⟩,frames⟩ :=
    KeyHandoff.before_user plan.toPrefix rfl (cov.mono hl) (fun hit => hit) hl adj.later
  have atC := (span.traced rfl (cov.mono hl)).2.1
  subst c
  have lo := span.fold (fun k _ => l ≤ k) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le.step h
  have last : (view (traceWith e sig b r)).pc = 0x200cae := out.elim (·.pc) (·.pc)
  have ne : l ≠ r := by
    intro eq
    have first : (view (traceWith e sig b l)).pc = 0x204d20 := mt.pc.trans hd.pc
    rw [eq,last] at first
    contradiction
  have keep : Protected (traceWith e sig b) (j+1) r := by
    intro u live k low high
    rcases Nat.lt_or_ge k l with early | late
    · have fr := before k (by omega) early
      exact Region.ofFrames (fr.tables.mono fun _ hp => .inl hp) fr.pool u
    exact ((frames u live).traced rfl (cov.mono hl)).2.2 k late high
  refine (keep.backward (entryInvariant entry)).trans ?_ hi
  rcases out with ordinary | changed
  · have rp := finishAt entry.src call pre src hist rd kp dk fresh hd mt ordinary
    exact afterReply ProcessFilePool.wideAnswer resume entry call
      (ProcessOutside.widenWrite entry call rp) nb (by omega) cov adj hi
  have rp := finishAtCwd entry.src call pre src hist rd kp dk fresh hd mt changed
  exact afterChdir resume entry call rp nb (by omega) cov adj hi

end Kernel.Proofs.Direct.ProcessFileBytes
