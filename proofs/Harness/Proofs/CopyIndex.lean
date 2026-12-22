import Harness.Proofs.CopyPinnedOps
import Harness.Proofs.HybridRows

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
variable {u l j pos : Nat} {mem mem' : Ram} {buf : Word}
variable {who : Fin 16}
open _root_.JobChannel.Harness (chunkMax)
open Pipes (Over Static Above)
open JobChannel.HTTPS.Agent.Low.Direct (atOffset atLoop atCheckedPC)
variable {d : Bool} {sp ret hub : Word}
open JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Batch Moved Mapped Place virtualAt stackBelow)
variable {entry : Nat} {src dst : Nat → Word}

open HybridBytes

theorem rebase (h : Reached r k root p) (eq : p = q) : Reached r k root q := eq ▸ h

theorem copyTable (o : Ordinary r) (h : Reached r k root (atOffset d 0x2059a3))
    (di : reg (stage r k) 7 = Roles.procAddr who) :
    Block r k 5 root (atOffset d 0x2059b8) [0,1] ∧ reg (stage r (k+5)) 0 = num who.val := by
  have h1 := op5a45 o (p := atOffset d 0x2059a3) h
    (by cases d; exact b2059a3; exact b205bc3)
  have h2 := indexDi o (p := atOffset d 0x2059a8) (rebase h1.dest (by cases d <;> rfl))
    (by cases d; exact b2059a8; exact b205bc8)
  have h3 := subBase o (p := atOffset d 0x2059ab) (rebase h2.dest (by cases d <;> rfl))
    (by cases d; exact b2059ab; exact b205bcb)
  obtain ⟨h4,f4⟩ := shiftBase o (p := atOffset d 0x2059ae) (rebase h3.dest (by cases d <;> rfl))
    (by cases d; exact b2059ae; exact b205bce)
  have h5 := checkIndex o (p := atOffset d 0x2059b2) (rebase h4.dest (by cases d <;> rfl))
    (by cases d; exact b2059b2; exact b205bd2)
  refine ⟨⟨((h1.still.trans h2.still).trans (h3.still.trans h4.still)).trans h5.still,
    rebase h5.dest (by cases d <;> rfl),?_⟩,?_⟩
  · intro r nr
    rw [h5.other r (fun e => nr (by rw [e]; decide)),
        h4.other r (fun e => nr (by rw [e]; decide)),
        h3.other r (fun e => nr (by rw [e]; decide)),
        h2.other r (fun e => nr (by rw [e]; decide)),
        h1.other r (fun e => nr (by rw [e]; decide))]
  · rw [h5.val,lo,h4.val,h3.val,h2.val,h2.other 0 (by decide),h1.val,h1.other 7 (by decide),di]
    exact recover who

theorem processIndex (o : Ordinary r) (h : Reached r k root (atCheckedPC d 0x2059d3))
    (di : reg (stage r k) 7 = Roles.procAddr who) :
    Block r k 4 root (atCheckedPC d 0x2059e5) [0,7] ∧ reg (stage r (k+4)) 0 = num who.val := by
  have h1 := op5a45 o (p := atCheckedPC d 0x2059d3) h
    (by cases d; exact b2059d3; exact b205bf6)
  have h2 := op5a4a o (p := atCheckedPC d 0x2059d8) (rebase h1.dest (by cases d <;> rfl))
    (by cases d; exact b2059d8; exact b205bfb)
  obtain ⟨h3,f3⟩ := op58d9 o (p := atCheckedPC d 0x2059db) (rebase h2.dest (by cases d <;> rfl))
    (by cases d; exact b2059db; exact b205bfe)
  have h4 := spillIndex o (p := atCheckedPC d 0x2059df) (rebase h3.dest (by cases d <;> rfl))
    (by cases d; exact b2059df; exact b205c02)
  refine ⟨⟨(h1.still.trans h2.still).trans (h3.still.trans h4.still),
    rebase h4.dest (by cases d <;> rfl),?_⟩,?_⟩
  · intro r nr
    rw [h4.other r (fun e => nr (by rw [e]; decide)),
        h3.other r (fun e => nr (by rw [e]; decide)),
        h2.other r (fun e => nr (by rw [e]; decide)),
        h1.other r (fun e => nr (by rw [e]; decide))]
  · rw [h4.val,lo,h3.val,h2.val,h1.val,h1.other 7 (by decide),di]
    exact recover who

end Transfer
end JobChannel.HTTPS.Agent.Low
