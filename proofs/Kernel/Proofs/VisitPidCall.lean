import Kernel.Proofs.SlotAnswerFramed
import Kernel.Proofs.ProcessRunDriverReplay
import Kernel.Proofs.RoleLoaderDebugProtected

variable [Kernel.Proofs.NetworkConfig]

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked Safe.check_runnable
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked Safe.check_block
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked Safe.result_store
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked Safe.unwind
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked Safe.Reply.nonblocking
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked Safe.Rejected.answer
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked Safe.routeGetpid
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked Safe.tail2083a2
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked getpid
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked afterPop
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked dispatchPid
slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.SysTransition.History
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked getpidAnswer

slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed Safe.check_runnable
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed Safe.check_block
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed Safe.result_store
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed Safe.unwind
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed Safe.Reply.nonblocking
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed Safe.Rejected.answer
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed Safe.routeGetpid
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed Safe.tail2083a2
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed getpid
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed afterPop
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed dispatchPid
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Checked
  Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow.Framed getpidAnswer

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

theorem debugProtection (hb : Booted pin w e b) :
    NetRun.DenialVisit.DebugProtection w e sig b :=
  fun actual db entry pre => NetRun.debugDeliveryProtected hb actual db entry pre

end Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow
