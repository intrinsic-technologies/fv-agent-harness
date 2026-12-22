import Harness.Proofs.CopyLoop

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open X86Proofs.VM Loop
namespace Transfer
open Startup Startup.Window
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16} {live : Present}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}
open JobChannel.HTTPS.Agent.Low.Direct (rest directOffset)

theorem loopExit {first : Nat} {len : Nat} (o : Ordinary r)
    (frame : Frame r entry first who ret)
    (mv : Moved r first k src dst len (StackPart (reg (stage r first) 4)))
    (batch : Batch (r.state first).cpu.external src dst len)
    (ptr : reg (stage r k) 4 = reg (stage r first) 4)
    (cur : Cursor r k root who d buf hub 0) (low : ret.toNat < 2^32) :
    Unwound r entry k (k+11) root ret 0 := by
  have lower := cur.idx.lo
  rw [ptr] at lower
  have saved := frame.words.survive ⟨mv.above batch lower,ptr⟩
  exact finish o cur ⟨ptr.trans frame.pos,saved⟩ low

end Transfer
end JobChannel.HTTPS.Agent.Low
