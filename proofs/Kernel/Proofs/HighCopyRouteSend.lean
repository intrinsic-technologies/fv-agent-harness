import Kernel.Proofs.HighCopyRouteRx
import Kernel.Proofs.HighCopyStackTxEarly
import Kernel.Proofs.HighCopyStackTxGuard

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.Route
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.NetRun.Send (Fits ToCopy CopyResult)
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall)
open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert
  (SendWindow SendLog sendBound startBuffers startLog branchCost TxOutcome)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

highcopy_route_rule ProcessRun.checkCap
highcopy_route_rule DwordCompare.txCap
highcopy_route_rule DwordCompare.online
highcopy_route_rule DwordCompare.txOnline
highcopy_route_rule DwordCompare.txEnter
highcopy_route_rule DwordCompare.txCheck
highcopy_route_rule DwordCompare.txBegin
highcopy_route_rule DwordCompare.txExit
highcopy_route_rule NetRun.Send.leave
highcopy_route_rule NetRun.Send.checkLength
highcopy_route_rule NetRun.Send.invalidLength
highcopy_route_rule NetRun.Send.copyCall
highcopy_route_rule NetRun.Send.checkCopy
highcopy_route_rule NetRun.Send.setupFilter
highcopy_route_rule NetRun.Send.failedCopy
highcopy_route_rule NetRun.Send.copied
highcopy_route_rule NetRun.Send.enterCopy
highcopy_route_rule DwordCompare.txOfflineExit
highcopy_route_rule DwordCompare.txOffline
highcopy_route_rule HighCert.txEarly
highcopy_route_rule HighCert.txBranch

end Kernel.Proofs.Direct.SlotModel.StackOnly.Route
