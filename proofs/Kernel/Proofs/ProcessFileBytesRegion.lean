import Kernel.Proofs.ProcessFileBytesPreserve
import Kernel.Proofs.ByteFrame

namespace Kernel.Proofs.Direct.ProcessFileBytes
open Kernel.Spec.Layout Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
set_option autoImplicit false

def Region (u : Files.Inode) (p : Addr) : Prop :=
  Window (0x222ae0 + 8296 * u.val) 16 p ∨
  Window (0x222ae0 + 8296 * u.val + 104) 8192 p ∨
  c6iMetalLayout.ramfsPool.contains p

def Protected (s : TraceStates) (i j : Nat) : Prop :=
  ∀ u : Files.Inode, 0 < Files.size (s j).cpu.external u →
    ∀ k, i ≤ k → k < j → Frame (Region u) (s k).cpu.external (s (k+1)).cpu.external

end Kernel.Proofs.Direct.ProcessFileBytes
