import Harness.Proofs.KernelMemcpy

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

namespace Direct
open X86Proofs.CFG X86Proofs.Lift X86Proofs.VM
variable {pa va : Word} {mem : Ram}
open Pipes
variable {l u : Nat} {P Q : Word → Prop} {w z : Word}
open Loop Transfer
variable {src dst : Nat → Word} {len : Nat} {y : Word}
variable {sp ret : Word}

def atOffset (toUser : Bool) (p : Word) := if toUser then p + 0x220 else p

def atLoop (toUser : Bool) (p : Word) := if toUser then p + 0x230 else p

def atCheckedPC (toUser : Bool) (p : Word) := if toUser then p + 0x223 else p

theorem invoke {toUser : Bool} (o : Ordinary r)
    (h : Reached r k root (atLoop toUser 0x205a47)) (map : Mapped r k root)
    (room : Space (r.state k).cpu.external sp 2) (ptr : reg (stage r k) 4 = sp)
    (batch : Batch (r.state k).cpu.external src dst len)
    (di : reg (stage r k) 7 = virtualAt (dst 0)) (si : reg (stage r k) 6 = virtualAt (src 0))
    (dx : reg (stage r k) 2 = num len) (pos : 0 < len) (cap : len ≤ 4096) :
    let l := k+(10+5*len)
    Reached r l root (atLoop toUser 0x205a4c) ∧ reg (stage r l) 4 = sp ∧
      (∀ j, j ∉ copyClobbers → reg (stage r l) j = reg (stage r k) j) ∧
      Moved r k l src dst len (StackPart sp) := by
  have entry : Pushed r k root 0x206e60 (sp-8) (atLoop toUser 0x205a4c) := by
    cases toUser
    · exact call o (p := 0x205a47) h (by rw [ptr]) room.fst 0x1414 (by constructor; decide; decide; kernel_rfl) (by decide)
    · exact call o (p := 0x205c77) h (by rw [ptr]) room.fst 0x11e4 (by constructor; decide; decide; kernel_rfl) (by decide)
  have bound := stackBelow room.fst
  have size := room.fst.hi
  have front := Flow.push entry (Nat.le_of_eq bound)
  obtain ⟨done,stack,regs,moved⟩ := memcpy (ret := atLoop toUser 0x205a4c) o entry.dest
    (map.keep entry.high) (entry.keep room.rest.fst) entry.ptr ⟨entry.keep entry.entry,entry.top⟩
    (by cases toUser <;> decide) (batch.grow front)
    ((entry.regs 7 (by decide)).trans di) ((entry.regs 6 (by decide)).trans si)
    ((entry.regs 2 (by decide)).trans dx) pos cap
  have widen : ∀ x, StackPart (sp-8) x → StackPart sp x :=
    fun x hx => ⟨hx.1,by have := hx.2; omega⟩
  dsimp only
  rw [show k+(10+5*len) = k+1+7+5*len+2 by omega]
  refine ⟨done,stack.trans (BitVec.sub_add_cancel _ _),?_,
    (moved.weaken widen).before batch front (by omega)⟩
  exact fun j ne => (regs j ne).trans (entry.regs j (fun eq => ne (by rw [eq]; decide)))

end Direct
end JobChannel.HTTPS.Agent.Low
