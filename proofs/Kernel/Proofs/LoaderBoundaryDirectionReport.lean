import Kernel.Proofs.LoaderBoundaryDirectionSites
import Kernel.Proofs.RegistryPCReport

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
open X86.Machine Kernel.Spec Kernel.Spec.Platform Registry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Checked.Console.Report.Chunk.site {a pc ret : Addr} {bytes : List UInt8} {i : Nat}
    (h : Direct.Console.Report.Chunk pc ret i a bytes) :
    ∃ disp : BitVec 32, PC.Site (Marked Direct.Site) pc (Form.call disp) ∧
      pc+5+disp.signExtend 64 = 0x206e60 ∧ pc+5 = ret := by
  obtain ⟨disp,site,dest,back⟩ := PC.Checked.Console.Report.Chunk.site h
  exact ⟨disp,mark _ _ _ site (by intro x s; rfl),dest,back⟩

boundary_direction Console.Report.beginReport
boundary_direction Console.Leaf.enter
boundary_direction Console.Leaf.leave
boundary_direction Console.Wait.start
boundary_direction Console.Wait.leave
boundary_direction Console.Wait.LoopAt.sampled
boundary_direction Console.Decide.countExit
boundary_direction Console.Wait.request
boundary_direction Console.Wait.branch
boundary_direction Console.Tx.arm
boundary_direction Console.Tx.beginStream
boundary_direction Console.Tx.load
boundary_direction Console.Tx.advance
boundary_direction Console.Report.restore

end Kernel.Proofs.Direct.LoaderBoundary.Direction
