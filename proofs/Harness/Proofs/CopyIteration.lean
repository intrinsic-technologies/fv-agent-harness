import Harness.Proofs.CopySetup
import Harness.Proofs.StackCopyReturn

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

theorem iteration (o : Ordinary r) (cur : Cursor r k root who d buf hub n)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (mapped : IsMapped live buf.toNat) (pos : 0 < n) (cap : n ≤ 4096)
    (batch : Batch (r.state k).cpu.external src dst (chunk buf n))
    (beginAt : Begins d (userAt (homeOf who) buf) hub src dst) :
    let m := chunk buf n
    let l := k+(76+5*m)
    Moved r k l src dst m (StackPart (reg (stage r k) 4)) ∧
    reg (stage r l) 4 = reg (stage r k) 4 ∧
    Cursor r l root who d (buf + num m) (hub + num m) (n-m) := by
  obtain ⟨setup,pa,count,dx,di,si⟩ := prepare o cur words sparse mapped pos cap beginAt
  let sp := reg (stage r k) 4
  have front : Flow r k (k+60) (StackPart sp) := setup.flow
  have room := cur.room.move fun _ => front.cell
  have first := batch.grow front
  obtain ⟨gt,le⟩ := chunkBounds buf pos
  obtain ⟨here,ptr,regs,mv⟩ := Direct.invoke o setup.dest (map.keep setup.high)
    room (setup.kept 4 (by decide)) first di si dx gt (by omega)
  let j := k+60+(10+5*chunk buf n)
  have bd := cur.idx.hi
  have size : sp.toNat ≤ 0x1600000 := by unfold sp; omega
  have moved := mv.before batch front size
  obtain ⟨tail,ptr',cur'⟩ := cur.resume o here ptr (by
    intro i hi
    exact (regs i (by rcases hi with rfl|rfl|rfl|rfl <;> decide)).trans
      (setup.kept i (by rcases hi with rfl|rfl|rfl|rfl <;> decide)))
    ((regs 12 (by decide)).trans pa) ((regs 13 (by decide)).trans count) le mapped moved.flow
    (cur.idx.above (moved.above batch cur.idx.lo))
  dsimp only
  rw [show k+(76+5*chunk buf n) = j+4+2 by unfold j; omega]
  exact ⟨moved.after batch (.plain tail) size,ptr',cur'⟩

end Transfer
end JobChannel.HTTPS.Agent.Low
