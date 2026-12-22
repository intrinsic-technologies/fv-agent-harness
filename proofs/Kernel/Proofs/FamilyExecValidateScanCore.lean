import Kernel.Proofs.FamilyExecValidateHead
import Kernel.Proofs.RoleLoaderValidateRun

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.test
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.counters
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.locals
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.start
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.restore
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.reject
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.accept
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.start
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.testSize
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.fileBound
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.addressBound
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.setLimit
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.endBound
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.setup
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.segmentArgs
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.segment
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.offsetBound
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.scan
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.remaining
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.finish
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.run
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Check.accepted
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.accepted
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.checkRow
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.status
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.fail
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.increment
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.advance
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.route
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.reload
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.failed
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.fetch
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.resume
tamex_read SlotModel.StackCopy.ScanK.mark
tamex_read SlotModel.StackCopy.ScanK.storeTotals
tamex_read SlotModel.StackCopy.ScanK.finishMark
tamex_read SlotModel.StackCopy.ScanK.fold
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.classify
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.bad
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.eligible
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.dispatch
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.loadRow
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.reject
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.skipRow
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.rejectRow
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.gcycleA
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.flags
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.decideExit
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.decision
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.giterateA
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.rejectG
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.write
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.ProcRecovery.Scan.finish
tamex_read ProcRecovery.Validate.runGK

end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.ProcRecovery.Validate
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem runGKS {s ret src info : Addr} {x y : View} (h : Caller s ret src info x)
    (a : Ready s src info x y)
    (cnt : 1 ≤ (Count.value y.ram).toNat ∧ (Count.value y.ram).toNat ≤ 16) :
    SlotModel.StackCopy.SCertX (Scan.scanCostG src y.ram) y (fun z =>
      Frame (Scan.outside s) y.ram z.ram ∧
      ((¬ stops src y.ram ∧ ∃ acc, Scan.Complete s src info y.regs[0] (Count.value y.ram) acc z) ∨
        (stops src y.ram ∧ Scan.ScanRejected s info z))) :=
  SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.ProcRecovery.Validate.runGK h a cnt

end Kernel.Proofs.Direct.ProcRecovery.Validate
