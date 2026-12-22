import Kernel.Proofs.RegistryPCIdent
import Kernel.Proofs.RegistryPCHigh
import Kernel.Proofs.ProcRecoveryValidatePublic
import Kernel.Proofs.UserMapRunPagePublic
import Kernel.Proofs.RoleLoaderValidateLoad
import Kernel.Proofs.RegistryPCPrepare
import Kernel.Proofs.ConsoleRunBanner
import Kernel.Proofs.ConsoleRunSuffix

namespace Kernel.Proofs.Registry.PC
open X86.Machine Kernel.Spec Kernel.Spec.Platform Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem Checked.Console.Report.Chunk.site {a pc ret : Addr} {bytes : List UInt8} {i : Nat}
    (h : Direct.Console.Report.Chunk pc ret i a bytes) :
    ∃ disp : BitVec 32, PC.Site Direct.Site pc (Form.call disp) ∧
      pc+5+disp.signExtend 64 = 0x206e60 ∧ pc+5 = ret := by
  obtain ⟨disp,site,dest,back⟩ := h.site
  exact ⟨disp,⟨site,by cases h <;> decide⟩,dest,back⟩

registry_mixed Console.Report.beginReport
registry_mixed Console.Leaf.enter
registry_mixed Console.Leaf.leave
registry_mixed Console.Wait.start
registry_mixed Console.Wait.leave
registry_mixed Console.Wait.LoopAt.sampled
registry_mixed Console.Decide.countExit
registry_mixed Console.Wait.request
registry_mixed Console.Wait.branch
registry_mixed Console.Tx.arm
registry_mixed Console.Tx.beginStream
registry_mixed Console.Tx.load
registry_mixed Console.Tx.advance
registry_mixed Console.Report.restore

end Kernel.Proofs.Registry.PC
