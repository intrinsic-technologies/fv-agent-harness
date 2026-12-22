import Kernel.Proofs.ProcessFileBytesDescriptor
import Kernel.Proofs.ProcessFileBytesIO
import Kernel.Proofs.ProcessOutWriteNoFileFrame
import Kernel.Proofs.ProcessOutVectorNoFile
import Kernel.Proofs.ProcessOutVectorFinish
import Kernel.Proofs.FamilyVectorIOFreshWrite

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessOutside (NoFile NoFilePlan VectorNoFilePlan InodeTick WriteCheck writeBody widenWrite)
open ProcessView.Files (File)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n k l : Nat} {i : Fin 16} {ip : Addr}

theorem scalarOther (plan : NoFilePlan)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (other : NoFile (traceWith e sig b j).cpu.external i (traceWith e sig b j).cpu.GPR[7])
    (arrived : ProcessFiles.Arrived w e sig b j i ip 1 k c) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig InodeTick cost k c (RepliedW w e sig b j i ip) := by
  have safe : NoFile c.cpu.external i (view c).regs[6] := by
    rw [arrived.scalar.fd]
    exact other.frame arrived.scalar.tables
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,_,_,_,fresh,hd,mt⟩ := id arrived
  obtain ⟨ready,seg,wsrc,code⟩ := writeEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,body⟩ := plan (C := i ≠ 0) (sig := sig) (k := k)
    call.env rd.world id wsrc safe ready seg code
  refine ⟨cost,pos,(body.history.map (Q := InodeTick) (fun _ _ _ _ _ hit => hit.2)).weaken ?_⟩
  rintro t d ⟨path,_,⟨post,cc⟩,_⟩
  obtain ⟨ticks,secure,mx,_⟩ := writeBody arrived
    (path.map (Q := WriteCheck w e sig (i ≠ 0)) fun _ _ _ _ _ hit => hit.1)
  exact widenWrite ent call (finishOf ent.src call pre src hist rd kc kp dk fresh hd mt
    ticks secure mx post (fun _ out => writeDone rfl wsrc out) cc)

theorem vectorOther (plan : VectorNoFilePlan)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (other : NoFile (traceWith e sig b j).cpu.external i (traceWith e sig b j).cpu.GPR[7])
    (arrived : ProcessFiles.Arrived w e sig b j i ip 3 k c) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig InodeTick cost k c (RepliedW w e sig b j i ip) := by
  have safe : NoFile c.cpu.external i (view c).regs[6] := by
    rw [arrived.scalar.fd]
    exact other.frame arrived.scalar.tables
  obtain ⟨_,_,pre,src,hist,rd,kc,kp,dk,_,_,_,fresh,hd,mt⟩ := id arrived
  obtain ⟨ready,seg,caller,env,fs,_,io,code⟩ :=
    writevFreshEntry call ent.src pre src hist rd kc fresh hd mt
  obtain ⟨cost,pos,body⟩ := plan (C := i ≠ 0) (sig := sig) (j := k)
    call.env caller env (by decide) id safe ready seg fs io code
  refine ⟨cost,pos,(body.history.map (Q := InodeTick) (fun _ _ _ _ _ hit => hit.2)).weaken ?_⟩
  rintro t d ⟨path,_,post,cc⟩
  obtain ⟨ticks,secure,mx,_⟩ := writeBody arrived
    (path.map (Q := WriteCheck w e sig (i ≠ 0)) fun _ _ _ _ _ hit => hit.1)
  exact widenWrite ent call (finishAt ent.src call pre src hist rd kp dk fresh hd mt
    (writevEndAt kc ticks secure mx post cc))

theorem otherWrite (answer : ProcessFilePool.WideAnswer) (history : UserScans)
    (schedule : ScanBound) (scalar : NoFilePlan) (vector : VectorNoFilePlan)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (num : ProcessView.nr (traceWith e sig b) j = 1 ∨ ProcessView.nr (traceWith e sig b) j = 3)
    (absent : ¬ ∃ o u, File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u)
    (cov : CoveredPrefix e sig b l) (adj : Adjacent (traceWith e sig b) j l) :
    Visit (traceWith e sig b) j l := by
  have other := excludeRegular ent.src.resources.tables absent
  refine Backward.unselected ?_ call.start.origin.entered absent
  rcases num with one | three
  · have ax : regRax (traceWith e sig b j).cpu = 1 := BitVec.eq_of_toNat_eq one
    exact ioFrames answer history schedule ent call one (by decide)
      (by rw [ax]; unfold Assembly.Slice.RetryNumber; decide) (fun _ => other)
      cov adj (fun arrived => scalarOther scalar ent call other arrived)
  have ax : regRax (traceWith e sig b j).cpu = 3 := BitVec.eq_of_toNat_eq three
  exact ioFrames answer history schedule ent call three (by decide)
    (by rw [ax]; unfold Assembly.Slice.RetryNumber; decide) (fun _ => other)
    cov adj (fun arrived => vectorOther vector ent call other arrived)

end Kernel.Proofs.Direct.ProcessFileBytes
