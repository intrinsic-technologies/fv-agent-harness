import Kernel.Proofs.ProcessOutsideAnswer
import Kernel.Proofs.VisitPidCall

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

outside_driver Safe.tail_call

outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid Safe.check_runnable
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid Safe.check_block
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid Safe.result_store
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid Safe.unwind
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid Safe.Reply.nonblocking
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid Safe.Rejected.answer
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid Safe.routeGetpid
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid Safe.tail2083a2
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid getpid
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid afterPop
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid dispatchPid
outside_driver_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed
  Kernel.Proofs.Direct.ProcessOutside.Pid getpidAnswer

theorem pidWithPeers : NumberWithPeers 31 := by
  intro w e sig b j i n ip ent call nr
  have raw : regRax (traceWith e sig b j).cpu = 31 := BitVec.eq_of_toNat_eq (by rw [nr]; rfl)
  exact answerWithPeers (r := History.pid (traceWith e sig b) j i) (cost := 202) ent call (by decide)
    (fun src => Pid.getpidAnswer src raw)

theorem pidPlan : PidPlan := by
  intro _ _ _ _ _ _ _ _ ent call nr
  exact (pidWithPeers ent call nr).weaken fun stop => stop.1

theorem getpidRow : Row (fun nr => nr = 31) := by
  intro _ _ _ _ _ _ _ _ _ ent call nr _ lt
  exact ofFilePlan ent lt (pidPlan ent call nr)

end Kernel.Proofs.Direct.ProcessOutside
