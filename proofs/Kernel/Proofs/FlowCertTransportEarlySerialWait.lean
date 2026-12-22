import Kernel.Proofs.FlowCertTransportEarlySerialRule
import Kernel.Proofs.ColdGuardPagingNicReset
import Kernel.Proofs.UserCopyRunSlotUAccess

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 750000

theorem Checked.Console.Report.Chunk.site {a pc ret : Addr} {bytes : List UInt8} {i : Nat}
    (h : Direct.Console.Report.Chunk pc ret i a bytes) :
    ∃ disp : BitVec 32, Site Direct.Site pc (Form.call disp) ∧
      pc+5+disp.signExtend 64 = 0x206e60 ∧ pc+5 = ret := by
  obtain ⟨disp,site,dest,back⟩ := h.site
  exact ⟨disp,⟨site,by cases h <;> decide,by cases h <;> decide⟩,dest,back⟩

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Report.beginReport
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Leaf.enter
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Leaf.leave
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Wait.start
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Wait.leave
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Wait.LoopAt.sampled
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Decide.countExit
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Wait.request
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Wait.branch
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Tx.arm
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Tx.beginStream
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Tx.load
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Tx.advance
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.Console.Report.restore

early_console poll
early_console emit
early_console Control.advance
early_console configure
early_console transmit
early_console Position.build
early_console Leaf.prepare
early_console Leaf.finish
early_console Leaf.invoke
early_console Report.beginPlan
early_console Wait.beginCall
early_console Wait.samplePlan
early_console Wait.countdownPlan
early_console Wait.spinPlan
early_console Wait.runPlan
early_console Wait.invokePlan
early_console Wait.testRequestPlan
early_console Tx.Sending.put
early_console Tx.Sending.next
early_console Tx.Configured.start
early_console Tx.streamPlan
early_console Tx.setupOrExitPlan
early_console Tx.outputPlan
early_console Report.suffixPlan
early_console Report.Queried.transmit
end Kernel.Proofs.Direct.NetRun.Early
