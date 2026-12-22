import Kernel.Proofs.LoaderBoundaryPid
import Kernel.Proofs.NicExecGuard

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace LoaderBoundary

def updated (next : Addr) (x : View) : View :=
  let pid := memLoad x.ram 0x20d1f4 32
  let succ := (pid.setWidth 64 + 1).setWidth 32
  ⟨next,Vector.set (Vector.set x.regs 0 (pid.setWidth 64) (by decide)) 1 (succ.setWidth 64) (by decide),x.flags,
   memStore x.ram 0x20d1f4 succ⟩

theorem updated_allocated (pc : Addr) (x : View) : Allocated pc x (updated pc x) := by
  unfold updated
  simp only [inc32]
  refine ⟨rfl,by simp,by simp,?_,rfl,rfl⟩
  intro j hj h0 h1
  simp [Ne.symm h0,Ne.symm h1]

theorem pidLog (v : BitVec 32) : NicExec.SafeJournal (Write.store 0x20d1f4 v).journal :=
  .store (by decide) (by decide)

end LoaderBoundary

end Kernel.Proofs.Direct
