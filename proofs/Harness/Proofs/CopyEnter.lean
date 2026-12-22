import Harness.Proofs.CopyCheck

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

def entryCost (buf : Word) (n : Nat) := 69 + 9 * visits buf n

theorem enter (o : Ordinary r) (a : Entering r k root (atOffset d 0x205970) ret 11)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (row : Row who (r.state k).cpu.external) (di : reg (stage r k) 7 = Roles.procAddr who)
    (si : reg (stage r k) 6 = if d then buf else hub)
    (dx : reg (stage r k) 2 = if d then hub else buf) (cx : reg (stage r k) 1 = num n)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax) :
    let l := k+entryCost buf n
    Flow r k l (StackPart (reg (stage r k) 4)) ∧ Frame r k l who ret ∧
    Cursor r l root who d buf hub n := by
  obtain ⟨body,dest,proc⟩ := copyStart (buf := buf) (hub := hub) o a di si dx cx cap
  rw [ite_eq_right (Nat.ne_of_gt pos)] at dest
  have hi := a.stack.words.first.hi
  obtain ⟨checked,atIndex,restored⟩ := precheck o body dest proc sparse row (by omega) span pos cap
  dsimp only
  rw [show k+entryCost buf n = k+13+4+10+(31+9*visits buf n)+3+8 by unfold entryCost; omega]
  exact toIndex o checked atIndex restored

end Transfer
end JobChannel.HTTPS.Agent.Low
