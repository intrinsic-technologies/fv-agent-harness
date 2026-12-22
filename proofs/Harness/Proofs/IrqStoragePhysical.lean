import Harness.Proofs.IrqStorageHybrid
import Harness.Proofs.IrqPhysical

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open Channel RamfsPath
open _root_.JobChannel.HTTPS.Agent.Low.Direct (StackPart Seen)
open Sched (M)
open _root_.JobChannel.Harness (chunkMax)
open Transfer.HybridCopy

variable {v : Irq.View} {k l n : Nat} {sp ret root pa buf dst : Word}
  {who : Fin 16} {pipe : Harness.Pipe}

structure IrqCopy (r : KernelRun) (k l : Nat) (root ret sp : Word)
    (src dst : Nat → Word) (n : Nat) : Prop where
  result : IrqAbiReturn r k l root ret sp (fun x => StackPart sp x ∨ Seen dst n x)
  success : irqReg r l 0 = 0
  copied : ∀ i < n, (M r l)[dst i]? = (M r k)[src i]?
  global : GlobalConfinement (M r k) → GlobalConfinement (M r l)

end JobChannel.HTTPS.Agent.Low
