import Kernel.Proofs.ProcessFileBlocksForkRow
import Kernel.Proofs.VisitPidCall
import Kernel.Proofs.VisitRefusal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition (IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {P : Ram → Prop}

theorem getpidRow (frame : ∀ {m n}, Frame FsRun.Metadata m n → P m → P n)
    (answer : AfterAnswer P) : CallRow P (fun nr => nr = 31) := by
  intro w e sig b j i n ip l ent call num cov next old
  have nr : regRax (traceWith e sig b j).cpu = 31 := BitVec.eq_of_toNat_eq num
  exact framedResult frame answer ent call cov next old (m := 202)
    (r := SlotModel.SysTransition.History.pid (traceWith e sig b) j i) (by decide)
    fun src => SlotModel.SysTransition.GetpidRow.Framed.getpidAnswer src.origin nr

theorem refusedAt (frame : ∀ {m n}, Frame FsRun.Metadata m n → P m → P n)
    (answer : AfterAnswer P) {w e sig b j i n ip l}
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i) (call : IssuedCall w e sig b j i n ip)
    (refused : Assembly.Slice.Refused (regRax (traceWith e sig b j).cpu).toNat (traceWith e sig b) j)
    (cov : CoveredPrefix e sig b l) (next : NextUser (traceWith e sig b) j l)
    (old : P (traceWith e sig b j).cpu.external) : P (traceWith e sig b l).cpu.external := by
  rcases refused with large | ⟨raw,other⟩
  · exact framedResult frame answer ent call cov next old (m := 184)
      (r := SlotModel.SysTransition.noSys) (by decide)
      fun src => SlotModel.VisitRefusal.Framed.Safe.Origin.unknown_answer src.origin large
  have ax := SlotModel.SysTransition.ServiceNumber.of_toNat raw
  exact framedResult frame answer ent call cov next old (m := 200)
    (r := SlotModel.SysTransition.denied) (by decide)
    fun src => SlotModel.VisitRefusal.Framed.Safe.Origin.deny_answer src.origin other ax

theorem unknownRow (frame : ∀ {m n}, Frame FsRun.Metadata m n → P m → P n)
    (answer : AfterAnswer P) : CallRow P (fun nr => 37 ≤ nr) := by
  intro w e sig b j i n ip l ent call num cov next old
  exact refusedAt frame answer ent call (.inl num) cov next old

end Kernel.Proofs.Direct.ProcessFiles.Regular
