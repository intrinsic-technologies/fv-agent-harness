import Harness.Proofs.PipeCopyArguments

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

theorem test0 (o : Ordinary r) (h : Reached r k root 0x202643) :
    Retained r k root 0x202646 ∧
    cc (stage r (k+1)) 5 = decide (reg (stage r k) 0 ≠ 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have part : Slice 0x202643 [0x48,0x85,0xc0] := by
    constructor
    · decide
    · decide
    · kernel_rfl
  obtain ⟨t,step,e⟩ := plain h _
    (test_r64_r64_effect_step 0x202643 0x48 0xc0 (by decide) rfl)
    (test_r64_r64_effect_exact 0x202643 0x48 0xc0 (by decide) rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 0 &&& reg (stage r k) 0) == 0) :=
    e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 5 = _
  rw [cc,condHolds_5,zero,BitVec.and_self]
  simp
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

theorem test1 (o : Ordinary r) (h : Reached r k root 0x20286d) :
    Retained r k root 0x202870 ∧
    cc (stage r (k+1)) 5 = decide (reg (stage r k) 1 ≠ 0) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  have part : Slice 0x20286d [0x48,0x85,0xc9] := by
    constructor
    · decide
    · decide
    · kernel_rfl
  obtain ⟨t,step,e⟩ := plain h _
    (test_r64_r64_effect_step 0x20286d 0x48 0xc9 (by decide) rfl)
    (test_r64_r64_effect_exact 0x20286d 0x48 0xc9 (by decide) rfl)
    h.pc part rfl rfl
  have zero : (flags t).ZF = ((reg (stage r k) 1 &&& reg (stage r k) 1) == 0) :=
    e.flags.2.2.2.1
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  change cc t 5 = _
  rw [cc,condHolds_5,zero,BitVec.and_self]
  simp
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]

abbrev callee (j : BitVec 5) := j = 3 ∨ j = 4 ∨ j = 5 ∨ 12 ≤ j.toNat ∧ j.toNat ≤ 15

structure Resumed (r : KernelRun) (k l : Nat) (root q : Word) : Prop where
  still : Still r k l
  dest : Reached r l root q
  regs : ∀ j, callee j → reg (stage r l) j = reg (stage r k) j
  fault : reg (stage r l) 0 = 0xfffffffffffffff2

def readTarget (v : Word) : Word := if decide (v ≠ 0) then 0x202686 else 0x20264f
def writeTarget (v : Word) : Word := if decide (v ≠ 0) then 0x2028b9 else 0x202872

theorem readResume (o : Ordinary r) (h : Reached r k root 0x202643) :
    Resumed r k (k+3) root (readTarget (reg (stage r k) 0)) := by
  obtain ⟨a,ccA⟩ := test0 o h
  obtain ⟨b,f⟩ := toFault o a.dest
  have cond : cc (stage r (k+2)) 5 = decide (reg (stage r k) 0 ≠ 0) := by
    exact (congrArg (condHolds 5) f).trans ccA
  have c := branch o b.dest 0x37 _ cond (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨(a.still.trans b.still).trans c.still,?_,?_,(c.regs 0).trans b.val⟩
  · exact c.dest
  · intro j hc
    have ne : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hc
    exact (c.regs j).trans ((b.other j ne).trans (a.regs j))

theorem writeResume (o : Ordinary r) (h : Reached r k root 0x202863) :
    Resumed r k (k+4) root (writeTarget (reg (stage r k) 0)) := by
  have a := fromRet o h
  have b := fromFault o a.dest
  obtain ⟨c,ccC⟩ := test1 o b.dest
  rw [b.other 1 (by decide),a.val] at ccC
  have e := branch o c.dest 0x47 _ ccC (by constructor; decide; decide; kernel_rfl) (by decide)
  refine ⟨((a.still.trans b.still).trans c.still).trans e.still,?_,?_,
    (e.regs 0).trans ((c.regs 0).trans b.val)⟩
  · exact e.dest
  · intro j hc
    have ne : j ≠ 0 := by rintro rfl; exact (by decide : ¬callee 0) hc
    have one : j ≠ 1 := by rintro rfl; exact (by decide : ¬callee 1) hc
    exact (e.regs j).trans ((c.regs j).trans ((b.other j ne).trans (a.other j one)))

end JobChannel.HTTPS.Agent.Low
