import Harness.Proofs.CopyExit
import Harness.Proofs.CopyEnter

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

def copyCost (buf : Word) (n : Nat) := 80 + 85 * visits buf n + 5*n

theorem procedure (o : Ordinary r)
    (a : AtCall r k root (atOffset d 0x205970) ret sp (Roles.procAddr who)
      (if d then buf else 0x629980) (if d then 0x629980 else buf) (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 11)
    (map : Direct.Mapped r k root) (words : BulkRow who (r.state k).cpu.external)
    (sparse : Sparse (homeOf who) live (r.state k).cpu.external)
    (span : Span live buf.toNat n) (pos : 0 < n) (cap : n ≤ chunkMax)
    (batch : Batch (r.state k).cpu.external src dst n)
    (beginAt : Begins d (userAt (homeOf who) buf) 0x629980 src dst) :
    let l := k+copyCost buf n
    Pipes.Back r k l root ret sp ∧ reg (stage r l) 0 = 0 ∧ Moved r k l src dst n (StackPart sp) := by
  have stack : Stack r k 11 [ret] := Stack.start (by rw [a.ptr]; exact room)
    (by rw [a.ptr]; exact ⟨a.cell,a.top⟩)
  obtain ⟨front,frame,cur⟩ := enter (hub := 0x629980) o (d := d) (ret := ret) ⟨a.dest,stack,low⟩ sparse
    words.toRow a.process a.toPtr a.fromPtr a.count span pos cap
  have hi := stack.words.first.hi
  have lo := stack.words.first.lo
  have top : (reg (stage r k) 4).toNat ≤ 0x1600000 := by omega
  have high := stackHigh front top
  have b := batch.grow front
  obtain ⟨mv,ptr,_,_,done⟩ := copyLoop o cur (map.keep high)
    (words.move (stackStatic front).frame) (keptTables high.ram sparse) span pos cap b beginAt
  have back := loopExit o frame mv b ptr done low
  have bound : (reg (stage r (k+entryCost buf n)) 4).toNat ≤ (reg (stage r k) 4).toNat := by
    rw [frame.pos,BitVec.toNat_sub,show (72 : Word).toNat = 72 from rfl]
    omega
  have widen : ∀ x, StackPart (reg (stage r (k+entryCost buf n)) 4) x → StackPart (reg (stage r k) 4) x :=
    fun _ hx => ⟨hx.1,Nat.lt_of_lt_of_le hx.2 bound⟩
  have moved := ((mv.weaken widen).before batch front top).after batch (.plain back.steps) top
  dsimp only
  rw [show k+copyCost buf n = k+entryCost buf n+loopCost buf n+11 by
    unfold copyCost entryCost loopCost; omega]
  rw [←a.ptr]
  refine ⟨⟨back.dest,back.ptr,back.saved,?_⟩,back.answer,moved⟩
  intro x ge hx
  rw [stepUp stack.words.first.toCell] at ge
  exact moved.above batch lo x (by omega) hx

end Transfer
end JobChannel.HTTPS.Agent.Low
