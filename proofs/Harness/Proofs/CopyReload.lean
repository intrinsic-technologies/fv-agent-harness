import Harness.Proofs.CopyChunk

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
open JobChannel.HTTPS.Agent.Low.Direct (atOffset atLoop atCheckedPC)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

open HybridBytes

theorem subCount (le : i ≤ n) : num n - num i = num (n-i) := by
  have eq : num (n-i) + num i = num n := by rw [num_add,Nat.sub_add_cancel le]
  rw [←eq,BitVec.add_sub_cancel]

theorem reload (o : Ordinary r) (h : Reached r k root (atLoop d 0x205a4c))
    (bx : reg (stage r k) (userReg d) = buf) (left : reg (stage r k) 3 = num n)
    (buffer : reg (stage r k) (bounceReg d) = hub) (count : reg (stage r k) 13 = num i) (le : i ≤ n) :
    Block r k 4 root (atLoop d 0x2059f0) [3,14,15] ∧
      reg (stage r (k+4)) (userReg d) = buf + num i ∧ reg (stage r (k+4)) 3 = num (n-i) ∧
      reg (stage r (k+4)) (bounceReg d) = hub + num i := by
  cases d
  · change reg (stage r k) 14 = buf at bx
    change reg (stage r k) 15 = hub at buffer
    have h1 := op5d7f o (p := 0x205a4c) h b205a4c
    have h2 := op5b5f o (p := 0x205a4f) h1.dest b205a4f
    have h3 := decreaseCount o (p := 0x205a52) h2.dest b205a52
    have h4 := jump8 o (p := 0x205a55) h3.dest 0x99 b205a55 (by decide)
    refine ⟨⟨((h1.still.trans h2.still).trans (h3.still.trans h4.still)),h4.dest,?_⟩,?_,?_,?_⟩
    · intro r nr
      rw [h4.regs r,
          h3.other r (fun e => nr (by rw [e]; decide)),
          h2.other r (fun e => nr (by rw [e]; decide)),
          h1.other r (fun e => nr (by rw [e]; decide))]
    · change reg (stage r (k+4)) 14 = _
      rw [h4.regs,h3.other 14 (by decide),h2.val,h1.other 14 (by decide),h1.other 13 (by decide),bx,count]
    · rw [h4.regs,h3.val,h2.other 3 (by decide),h1.other 3 (by decide),h2.other 13 (by decide),h1.other 13 (by decide),left,count,subCount le]
    · change reg (stage r (k+4)) 15 = _
      rw [h4.regs,h3.other 15 (by decide),h2.other 15 (by decide),h1.val,buffer,count]
  · change reg (stage r k) 15 = buf at bx
    change reg (stage r k) 14 = hub at buffer
    have h1 := op5b5f o (p := 0x205c7c) h b205c7c
    have h2 := op5d7f o (p := 0x205c7f) h1.dest b205c7f
    have h3 := decreaseCount o (p := 0x205c82) h2.dest b205c82
    have h4 := jump8 o (p := 0x205c85) h3.dest 0x99 b205c85 (by decide)
    refine ⟨⟨((h1.still.trans h2.still).trans (h3.still.trans h4.still)),h4.dest,?_⟩,?_,?_,?_⟩
    · intro r nr
      rw [h4.regs r,
          h3.other r (fun e => nr (by rw [e]; decide)),
          h2.other r (fun e => nr (by rw [e]; decide)),
          h1.other r (fun e => nr (by rw [e]; decide))]
    · change reg (stage r (k+4)) 15 = _
      rw [h4.regs,h3.other 15 (by decide),h2.val,h1.other 15 (by decide),h1.other 13 (by decide),bx,count]
    · rw [h4.regs,h3.val,h2.other 3 (by decide),h1.other 3 (by decide),h2.other 13 (by decide),h1.other 13 (by decide),left,count,subCount le]
    · change reg (stage r (k+4)) 14 = _
      rw [h4.regs,h3.other 14 (by decide),h2.other 14 (by decide),h1.val,buffer,count]

theorem nonnull (o : Ordinary r) (h : Reached r k root (atLoop d 0x2059f0))
    (nz : reg (stage r k) 12 ≠ 0) : Block r k 2 root (atLoop d 0x2059f5) [] := by
  obtain ⟨h1,f1⟩ := op5a60 o h (by cases d; exact b2059f0; exact b205c20)
  have cond : cc (stage r (k+1)) 4 = false := by rw [f1,decide_eq_false nz]
  have h2 := cond8 o (p := atLoop d 0x2059f3) (rebase h1.dest (by cases d <;> rfl))
    4 0x62 false cond (by cases d; exact b2059f3; exact b205c23) (by cases d <;> decide)
  exact ⟨h1.still.trans h2.still,rebase h2.dest (by cases d <;> rfl),
    fun j _ => (h2.regs j).trans (h1.regs j)⟩

end Transfer
end JobChannel.HTTPS.Agent.Low
