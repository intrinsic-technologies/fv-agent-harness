import Harness.Proofs.PipeEpilogue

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

open Pipes Loop
variable {u l : Nat} {w : Word} {mem mem' : Ram}

variable {ret v0 : Word}

variable {entry : Nat} {wr : Bool}

structure Returning (r : KernelRun) (entry k : Nat) (wr : Bool) (ret : Word) : Prop where
  addr : ret.toNat < 2^32
  ptr : reg (stage r k) 4 = reg (stage r entry) 4 - (if wr then 24 else 56)
  cells : Words (r.state k).cpu.external (reg (stage r k) 4)
    (if wr then writeStack r entry ret else readStack r entry ret)
  upper : wr = true → Upper r entry k

theorem Returning.keep (a : Returning r entry k wr ret) (keep : Kept r k l)
    (live : wr = true → Upper r k l) : Returning r entry l wr ret :=
  ⟨a.addr,keep.ptr.trans a.ptr,a.cells.survive keep,fun eq => (a.upper eq).trans (live eq)⟩

theorem Returning.read (a : Returning r entry k false ret) (o : Ordinary r)
    (h : Reached r k root 0x202686) :
    Unwound r entry k (k+8) root ret (reg (stage r k) 0) :=
  readExit o h a.ptr a.cells a.addr

theorem Returning.write (a : Returning r entry k true ret) (o : Ordinary r)
    (h : Reached r k root 0x2028b9) :
    Unwound r entry k (k+4) root ret (reg (stage r k) 0) :=
  writeExit o h a.ptr a.cells a.addr (a.upper rfl)

theorem Unwound.prepend (z : Unwound r entry l u root ret v0)
    (prior : Still r k l) : Unwound r entry k u root ret v0 :=
  ⟨prior.trans z.steps,z.dest,z.ptr,z.answer,z.saved⟩

theorem Returning.readSuccess (a : Returning r entry k false ret) (o : Ordinary r)
    (h : Reached r k root 0x202664) :
    Unwound r entry k (k+11) root ret (reg (stage r k) 3) := by
  have j : Retained r k root 0x2026fb :=
    jump32 o h 0x92 (by constructor; decide; decide; kernel_rfl) (by decide)
  have mv := readAnswer o j.dest
  have go : Retained r (k+2) root 0x202686 :=
    jump8 o mv.dest 0x86 (by constructor; decide; decide; kernel_rfl) (by decide)
  have prior : Still r k (k+3) := (j.still.trans mv.still).trans go.still
  have saved : Kept r k (k+3) :=
    ⟨.plain prior.frame,(go.regs 4).trans ((mv.other 4 (by decide)).trans (j.regs 4))⟩
  have fin := (a.keep saved (by intro eq; cases eq)).read o go.dest
  rw [go.regs,mv.val,j.regs] at fin
  exact fin.prepend prior

theorem Returning.writeSuccess (a : Returning r entry k true ret) (o : Ordinary r)
    (h : Reached r k root 0x2028b6) :
    Unwound r entry k (k+5) root ret (reg (stage r k) 3) := by
  have mv := writeAnswer o h
  have keep : Kept r k (k+1) := ⟨.plain mv.below,mv.other 4 (by decide)⟩
  have frame := a.keep keep (fun _ j hj => mv.other j (upper_regs j hj).1)
  have fin := frame.write o mv.dest
  rw [mv.val] at fin
  exact fin.prepend mv.still

end JobChannel.HTTPS.Agent.Low
