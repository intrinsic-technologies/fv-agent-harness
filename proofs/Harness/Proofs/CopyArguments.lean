import Harness.Proofs.CopyIndex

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

def userReg (d : Bool) : BitVec 5 := if d then 15 else 14
def bounceReg (d : Bool) : BitVec 5 := if d then 14 else 15

theorem copyArgs (o : Ordinary r) (h : Reached r k root (atOffset d 0x205981))
    (si : reg (stage r k) 6 = if d then buf else hub)
    (dx : reg (stage r k) 2 = if d then hub else buf) (cx : reg (stage r k) 1 = num n)
    (cap : n ≤ 4096) :
    Block r k 5 root (if n = 0 then atCheckedPC d 0x2059d3 else atOffset d 0x20598f) [3,14,15] ∧
      reg (stage r (k+5)) (userReg d) = buf ∧ reg (stage r (k+5)) 3 = num n ∧
      reg (stage r (k+5)) (bounceReg d) = hub := by
  have h1 := saveCount o (p := atOffset d 0x205981) h
    (by cases d; exact b205981; exact b205ba1)
  have h2 := saveDx o (p := atOffset d 0x205984) (rebase h1.dest (by cases d <;> rfl))
    (by cases d; exact b205984; exact b205ba4)
  have h3 := saveSi o (p := atOffset d 0x205987) (rebase h2.dest (by cases d <;> rfl))
    (by cases d; exact b205987; exact b205ba7)
  obtain ⟨h4,f4⟩ := op5987 o (p := atOffset d 0x20598a) (rebase h3.dest (by cases d <;> rfl))
    (by cases d; exact b20598a; exact b205baa)
  have zero : cc (stage r (k+4)) 4 = decide (n = 0) := by
    rw [f4,h3.other 1 (by decide),h2.other 1 (by decide),h1.other 1 (by decide),cx,
      Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · intro eq
      have len := num_small (i := n) (by omega)
      rw [eq] at len
      exact len.symm
    · intro eq; rw [eq]; rfl
  have h5 := cond8 o (p := atOffset d 0x20598d) (rebase h4.dest (by cases d <;> rfl))
    4 (if d then 0x47 else 0x44) (decide (n = 0)) zero
    (by cases d; exact b20598d; exact b205bad) (by cases d <;> decide)
  have x : reg (stage r (k+5)) 14 = if d then hub else buf := by
    rw [h5.regs,h4.regs,h3.other 14 (by decide),h2.val,h1.other 2 (by decide),dx]
  have y : reg (stage r (k+5)) 15 = if d then buf else hub := by
    rw [h5.regs,h4.regs,h3.val,h2.other 6 (by decide),h1.other 6 (by decide),si]
  refine ⟨⟨((h1.still.trans h2.still).trans (h3.still.trans h4.still)).trans h5.still,
    rebase h5.dest ?_,?_⟩,?_,?_,?_⟩
  · simp only [decide_eq_true_eq]
    cases d <;> split <;> rfl
  · intro r nr
    rw [h5.regs r,
        h4.regs r,
        h3.other r (fun e => nr (by rw [e]; decide)),
        h2.other r (fun e => nr (by rw [e]; decide)),
        h1.other r (fun e => nr (by rw [e]; decide))]
  · cases d; exact x; exact y
  · rw [h5.regs,h4.regs,h3.other 3 (by decide),h2.other 3 (by decide),h1.val,cx]
  · cases d; exact y; exact x

theorem moveRange (o : Ordinary r) (h : Reached r k root (atOffset d 0x20598f)) :
    Changed r k root (atOffset d 0x20598f + 3) 2 (reg (stage r k) (userReg d)) := by
  cases d
  · exact fromRange o h b20598f
  · exact toRange o h b205baf

theorem copyBounds (o : Ordinary r) (h : Reached r k root (atOffset d 0x20599a))
    (dx : reg (stage r k) 2 = buf) (bx : reg (stage r k) 3 = num n) (cap : n ≤ 4096) :
    Block r k 2 root (if 2^64 ≤ buf.toNat+n then atLoop d 0x205a5f else atOffset d 0x2059a3)
      [2] ∧ reg (stage r (k+2)) 2 = buf + num n := by
  obtain ⟨h1,f1⟩ := addCount o h (by cases d; exact b20599a; exact b205bba)
  have overflow : cc (stage r (k+1)) 2 = decide (2^64 ≤ buf.toNat+n) := by
    rw [f1,dx,bx,BitVec.toNat_add,num_small (by omega),Bool.eq_iff_iff,decide_eq_true_eq,
      decide_eq_true_eq]
    omega
  have h2 := cond32 o (p := atOffset d 0x20599d) (rebase h1.dest (by cases d <;> rfl))
    2 (if d then 0xcc else 0xbc) (decide (2^64 ≤ buf.toNat+n)) overflow
    (by cases d; exact b20599d; exact b205bbd) (by cases d <;> decide)
  refine ⟨⟨h1.still.trans h2.still,rebase h2.dest ?_,?_⟩,?_⟩
  · simp only [decide_eq_true_eq]
    cases d <;> split <;> rfl
  · intro j nj
    rw [h2.regs,h1.other j (by simpa using nj)]
  · rw [h2.regs,h1.val,dx,bx]

end Transfer
end JobChannel.HTTPS.Agent.Low
