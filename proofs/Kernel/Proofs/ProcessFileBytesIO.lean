import Kernel.Proofs.ProcessFileBytesIssued
import Kernel.Proofs.ProcessFileBytesPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open RunGuardCold.Fresh (RepliedW)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessOutside (NoFile InodeTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n k l num : Nat} {i : Fin 16} {ip : Addr}

theorem ioFrames (answer : ProcessFilePool.WideAnswer) (history : UserScans) (schedule : ScanBound)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : ProcessView.nr (traceWith e sig b) j = num) (small : num < 34)
    (eligible : Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu))
    (other : ProcessView.nr (traceWith e sig b) j ∈ [1,3] →
      NoFile (traceWith e sig b j).cpu.external i (traceWith e sig b j).cpu.GPR[7])
    (cov : CoveredPrefix e sig b l) (adj : Adjacent (traceWith e sig b) j l)
    (body : ∀ {t c}, ProcessFiles.Arrived w e sig b j i ip num t c →
      ∃ cost, 0 < cost ∧ Resume.PlanCost e sig InodeTick cost t c (RepliedW w e sig b j i ip)) :
    Backward (traceWith e sig b) j l := by
  obtain ⟨t,c,_,le,arrived,lo,actual,front⟩ := KeyHandoff.before_user
    (issuedArrival (num := num) ent call nr small) rfl call.covered
    (fun hit => hit.2.1) adj.order adj.later
  obtain ⟨cost,pos,plan⟩ := body arrived
  obtain ⟨m,d,long,hi,kept,path,rp⟩ :=
    Preserves.callback plan actual (cov.mono le) le adj.later fun hit => hit
  have atM := (path.traced actual (cov.mono le)).2.1
  subst d
  have before := (front.preserves (Nat.le_of_lt lo)).trans kept (by omega)
  exact (before ent.src.resources.tables.boot.fs).2.trans
    (afterIO answer history schedule ent call rp eligible other (by omega) cov adj hi) hi

end Kernel.Proofs.Direct.ProcessFileBytes
