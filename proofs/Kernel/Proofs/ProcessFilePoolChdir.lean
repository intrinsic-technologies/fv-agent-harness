import Kernel.Proofs.ProcessFilePoolChdirBody
import Kernel.Proofs.ProcessOutsideCwdRow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open RunGuardCold.Fresh (RepliedCwd finishAt finishAtCwd)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1100000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j r t n : Nat} {i : Fin 16} {ip : Addr}

theorem cwdAnswer (schedule : AnswerSchedule) (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : RepliedCwd w e sig b j i ip r (traceWith e sig b r))
    (nb : (view (traceWith e sig b r)).regs[0] ≠ KernelObjects.Dispatch.kBlock)
    (long : j+1+1 ≤ r) (rt : r ≤ t) (cov : CoveredPrefix e sig b t)
    (part : Interval (traceWith e sig b) j t) : Keeps (traceWith e sig b) r t := by
  have chk := (ent.log.user ent.src.user.cpu.ready.slot.user.cpl).1
  have ans :=
    Kernel.Proofs.OutsideCwdReply.Kernel.Proofs.Direct.RunGuardCold.Fresh.VisitChdir.answerLeafFCwd
      (cost := 1) call.env ent.here ent.src chk call rp long nb
  obtain ⟨m,d,lo,hi,path,actual,pick,res,_⟩ :=
    ProcessSwitch.byUser ans (fun hit => hit.1.1.kernel.priv.1) rfl (cov.mono rt) rt part.user
  have ticks := (path.traced rfl (cov.mono rt)).2.2
  have kept : Keeps (traceWith e sig b) r m := by
    apply keepsOfFrames
    intro k low high
    have fr := (ticks k low high).1.1.frame
    exact Image.joinMetadata (fr.mono fun _ hp => .inl (.inl (.inr hp)))
      (fr.mono fun _ hp => .inl (.inr hp))
  have stop : Assembly.Slice.AnswerStop w e sig b j i m d := ⟨_,pick.ready (by decide) res⟩
  intro fd desc u held
  exact kept.trans (schedule ent stop actual cov (by omega) hi
    (fun k low high => part.quiet k (by omega) high) part.user
    (fun k low high => part.live k (by omega) high)) (by omega) held

theorem chdirRow (occ : OccupiedAtUser) (schedule : AnswerSchedule) : Row (fun r => r = 16) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t ent call num cov part _ fd desc u held
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · change (regRax (traceWith e sig b j).cpu).toNat = 16 at num
    have nr : regRax (traceWith e sig b j).cpu = 16 :=
      BitVec.eq_of_toNat_eq (by rw [num]; rfl)
    exact fromPlan schedule ent cov part (ProcessOutside.answerPlan (r := 0xfffffffffffffff3)
      (cost := 162 + ((9 + 10) + (2 + (4 + 14)))) ent call (by decide)
      (fun o => ProcessOutside.Cwd.Change.closed o nr cap)) held
  obtain ⟨l,jl,hl,before,k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ :=
    entered (num := 16) ent call num (by decide) part
  have allowed := SlotModel.FsRun.FamilyFiles.allowedEntry ent.src src fresh hd mt cap
  obtain ⟨cost,plan⟩ :=
    Kernel.Proofs.FilePoolChdir.Kernel.Proofs.Direct.ProcessFileBytes.Chdir.body
      ProcessOutside.resolvePrefix ent.src call pre src hist fresh hd mt allowed rd kc hm
  obtain ⟨r,c,lo,hi,path,actual,⟨out,nb⟩,kept⟩ :=
    ProcessSwitch.byUser plan (fun hit => hit.1) rfl (cov.mono hl) hl part.user
  subst c
  have last : (view (traceWith e sig b r)).pc = 0x200cae := out.elim (·.pc) (·.pc)
  have ne : l ≠ r := by
    intro eq
    have first : (view (traceWith e sig b l)).pc = 0x204d20 := mt.pc.trans hd.pc
    rw [eq,last] at first
    contradiction
  have long : j+1+1 ≤ r := by omega
  have live : Occupied (traceWith e sig b t) := occ ent.here.boot cov part.user
  rcases out with ordinary | changed
  · have rp := finishAt ent.src call pre src hist rd kp dk fresh hd mt ordinary
    have after : Keeps (traceWith e sig b) r t :=
      nonblocking schedule ent call (ProcessOutside.widenWrite ent call rp) nb long hi cov part
    exact before.trans (releaseFinish (cov.mono hl) path kept rp.tables.balanced hi after live) jl held
  have rp := finishAtCwd ent.src call pre src hist rd kp dk fresh hd mt changed
  have after : Keeps (traceWith e sig b) r t := cwdAnswer schedule ent call rp nb long hi cov part
  exact before.trans (releaseFinish (cov.mono hl) path kept rp.tables.balanced hi after live) jl held

end Kernel.Proofs.Direct.ProcessFilePool
