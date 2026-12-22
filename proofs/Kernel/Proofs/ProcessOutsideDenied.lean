import Kernel.Proofs.ProcessOutsideAnswer
import Kernel.Proofs.VisitRefusalFramed

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open SlotModel.SysTransition
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

outside_driver Safe.routeNetTx
outside_driver Safe.routeNetRx
outside_driver Safe.routeReadApiToken
outside_driver Safe.select_raw
outside_driver Safe.select_service
outside_driver Safe.pointer_check

outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.Cert.retTo
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.epilogue
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.reject
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.raw_denied
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.raw_denied_at
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.unknown
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.Origin.fresh
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.Origin.denied
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.check_runnable
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.check_block
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.unwind
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.result_store
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.Reply.nonblocking
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.Rejected.answer
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.Origin.deny_answer
outside_driver_in Kernel.Proofs.Direct.SlotModel.VisitRefusal.Framed
  Kernel.Proofs.Direct.ProcessOutside.Reject Safe.Origin.unknown_answer

theorem denyWithPeers : DenyWithPeers := by
  intro w e sig b j i n ip ent call num cap
  apply answerWithPeers (r := 0xfffffffffffffff3)
    (cost := CopyGuard.Dispatch.freshCost (regRax (traceWith e sig b j).cpu).toNat + 4 + 14)
    ent call (by omega)
  intro x src
  have refused := Kernel.Proofs.OutsideFiles.Kernel.Proofs.Direct.ProcessFiles.denied src num cap
  have simple : Save.Safe.Proof
      (CopyGuard.Dispatch.freshCost (regRax (traceWith e sig b j).cpu).toNat + 4)
      x (ProcessFiles.Denial i x) :=
    SlotModel.FsRun.Fcntl.Quiet.sites (fun _ _ s => s.1) refused
  apply AvoidCert.bind (k := 14) simple
  rintro _ ⟨_,fresh,rej⟩
  exact Reject.Safe.Rejected.answer rej fresh src (by decide)

theorem denyPlan : DenyPlan := by
  intro _ _ _ _ _ _ _ _ ent call num cap
  exact (denyWithPeers ent call num cap).weaken fun stop => stop.1

theorem deny : Deny := by
  intro _ _ _ _ _ _ _ _ _ ent call num cap lt
  exact ofFilePlan ent lt (denyPlan ent call num cap)

theorem refusedWithPeers : RefusedWithPeers := by
  intro w e sig b j i n ip ent call which
  rcases which with nr | ⟨raw,other⟩
  · exact answerWithPeers (r := noSys) (cost := 184) ent call (by decide)
      (fun src => Reject.Safe.Origin.unknown_answer src nr)
  have nr := SlotModel.SysTransition.ServiceNumber.of_toNat raw
  exact answerWithPeers (r := SlotModel.SysTransition.denied) (cost := 200) ent call (by decide)
    (fun src => Reject.Safe.Origin.deny_answer src other nr)

theorem refusedPlan : RefusedPlan := by
  intro _ _ _ _ _ _ _ _ ent call which
  exact (refusedWithPeers ent call which).weaken fun stop => stop.1

theorem unknownRow : Row (fun nr => 37 ≤ nr) := by
  intro _ _ _ _ _ _ _ _ _ ent call nr _ lt
  exact ofFilePlan ent lt (refusedPlan ent call (.inl nr))

end Kernel.Proofs.Direct.ProcessOutside
