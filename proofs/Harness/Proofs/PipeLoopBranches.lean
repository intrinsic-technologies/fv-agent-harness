import Harness.Proofs.PipeCopyIndices
import X86Proofs.Refine.Lemma.Norm
import X86Proofs.Instructions.Inc.Generated.R.Triple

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

private theorem rex : RexWPrefix (0x48 : UInt8).toBitVec := by unfold RexWPrefix; decide

private theorem flagsEq {x y : StatusFlags}
    (h : (StatusFlagsOutcome.ofStatusFlags x).Allows y) : y = x := by
  cases x; cases y
  exact StatusFlags.mk.injEq .. |>.mpr h

theorem cmpNe {n : Nat} (x y : BitVec n) :
    condHolds 5 (cmpSpec x y) = decide (x.toNat ≠ y.toNat) := by
  have zero : condHolds 4 (cmpSpec x y) = decide (x.toNat = y.toNat) := by
    rw [condHolds_4,cmpSpec_ZF,Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
    exact ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
  rw [condHolds_5,←condHolds_4,zero]; simp

theorem incWriteCode : Slice 0x2028aa [0x48,0xff,0xc6] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem incWrite (o : Ordinary r) (h : Reached r k root 0x2028aa) :
    Changed r k root 0x2028ad 6 (reg (stage r k) 6 + 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x2028ad
    (inc_r64_effect_step 0x2028aa 0x48 0xc6 rex rfl rfl)
    (inc_r64_effect_exact 0x2028aa 0x48 0xc6 rex rfl rfl)
    h.pc incWriteCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 6,.flags,.rip]; simp; exact ne) rfl

theorem incReadCode : Slice 0x202628 [0x48,0xff,0xc1] := by
  constructor
  · decide
  · decide
  · kernel_rfl

theorem incRead (o : Ordinary r) (h : Reached r k root 0x202628) :
    Changed r k root 0x20262b 1 (reg (stage r k) 1 + 1) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h 0x20262b
    (inc_r64_effect_step 0x202628 0x48 0xc1 rex rfl rfl)
    (inc_r64_effect_exact 0x202628 0x48 0xc1 rex rfl rfl)
    h.pc incReadCode rfl rfl
  refine Fetched.change step o e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 1,.flags,.rip]; simp; exact ne) rfl

namespace Loop
def flags (s : Cpu) := StatusFlags.ofRFLAGS s.RFLAGS
def cc (s : Cpu) (i : BitVec 4) := condHolds i (flags s)

theorem compare (o : Ordinary r) (h : Reached r k root p) (op : UInt8)
    (mode : modrmMod op = 3) (part : Slice p [0x48,0x39,op]) :
    Retained r k root (p+3) ∧ flags (stage r (k+1)) =
      cmpSpec (reg (stage r k) (gprNumber 0 0 (modrmRm op)))
        (reg (stage r k) (gprNumber 0 0 (modrmReg op))) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (p+3)
    (cmp_r64_r64_effect_step p 0x48 op rex mode)
    (cmp_r64_r64_effect_exact p 0x48 op rex mode)
    h.pc part rfl rfl
  refine ⟨Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp) rfl),?_⟩
  rw [(Fetched.result step o).next o]
  exact flagsEq e.flags

theorem branch (o : Ordinary r) (h : Reached r k root p)
    (d : BitVec 8) (take : Bool) (cond : cc (stage r k) 5 = take)
    (part : Slice p (jccOpcode8 5 :: immBytes 8 d))
    (low : (branchTarget p 2 (d.signExtend 64)).toNat < 2^32) :
    Retained r k root (if take then branchTarget p 2 (d.signExtend 64) else p+2) := by
  letI := binding r k
  letI : MemoryLayout Uart.Bus := layout
  letI := fetch root
  letI := data root
  obtain ⟨t,step,e⟩ := plain h (if take then branchTarget p 2 (d.signExtend 64) else p+2)
    (jcc_rel8_effect_step p 5 d)
    (jcc_rel8_effect_exact p 5 d)
    ⟨h.pc,fun _ => low⟩ part rfl (by rw [←cond]; rfl)
  exact Fetched.keep step o (fun j => e.agrees.agree (.reg j) (by simp [jccEffect]) rfl)

inductive Side where
  | send | recv

def test : Side → Word
  | .send => 0x2028aa
  | .recv => 0x202628

def first : Side → Word
  | .send => 0x202890
  | .recv => 0x202610

def exit : Side → Word
  | .send => 0x2028b2
  | .recv => 0x202630

def delta : Side → BitVec 8
  | .send => 0xde
  | .recv => 0xe0

def cursor : Side → BitVec 5
  | .send => 6
  | .recv => 1

def pc (d : Side) (i n : Nat) := if i < n then first d else exit d

theorem inc (d : Side) (o : Ordinary r) (h : Reached r k root (test d)) :
    Changed r k root (test d + 3) (cursor d) (reg (stage r k) (cursor d) + 1) := by
  cases d
  · exact incWrite o h
  · exact incRead o h

theorem cmp (d : Side) (o : Ordinary r) (h : Reached r k root (test d + 3)) :
    Retained r k root (test d + 6) ∧ flags (stage r (k+1)) =
      cmpSpec (reg (stage r k) 3) (reg (stage r k) (cursor d)) := by
  cases d
  · exact compare o h 0xf3 rfl (by constructor; decide; decide; kernel_rfl)
  · exact compare o h 0xcb rfl (by constructor; decide; decide; kernel_rfl)

theorem jne (d : Side) (o : Ordinary r) (h : Reached r k root (test d + 6))
    (cond : cc (stage r k) 5 = decide (i < n)) :
    Retained r k root (pc d i n) := by
  have res := branch o h (delta d) _ cond
    (by cases d <;> (constructor; decide; decide; kernel_rfl))
    (by cases d <;> decide)
  simp only [decide_eq_true_eq] at res
  cases d <;> exact res

end Loop
end JobChannel.HTTPS.Agent.Low
