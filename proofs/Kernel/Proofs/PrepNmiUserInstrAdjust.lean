import Kernel.Proofs.UserInstrOperands
import X86Proofs.Instructions.Inc.Generated.R.Form
import X86Proofs.Instructions.Dec.Generated.R.Form

namespace Kernel.Proofs.Direct.UserInstr.Branch
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec
open scoped X86.Machine.Hardware X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {i : Fin 16} {s z : BusCpu} {c : Instruction_Context} {w : Nat}

theorem generalWidth (legacy : Prefix.Legacy s c) :
    ∃ w : Nat, (w = 16 ∨ w = 32 ∨ w = 64) ∧ c.operand_size = w := by
  have widths : c.operand_size = 16 ∨ c.operand_size = 32 ∨ c.operand_size = 64 := by
    rw [legacy.2.1,scanOperandSize]
    split
    · split
      · split <;> simp
      · exact .inr (.inr rfl)
    · split <;> simp
  rcases widths with h | h | h
  · exact ⟨16,.inl rfl,h⟩
  · exact ⟨32,.inr (.inl rfl),h⟩
  · exact ⟨64,.inr (.inr rfl),h⟩

def adjust (dec : Bool) (flags : Addr) (x : BitVec w) : BitVec w × StatusFlags :=
  if dec then decSpec (StatusFlags.ofRFLAGS flags) x else incSpec (StatusFlags.ofRFLAGS flags) x

def adjustReg (dec : Bool) (ip : Addr) (c : Instruction_Context) (rm : BitVec 3) :
    Prefix.SM Unit :=
  if dec then X86.Instructions.DEC_GPRv_FFr1 ip c rm else X86.Instructions.INC_GPRv_FFr0 ip c rm

theorem adjustReg_locked (dec : Bool) (ip : Addr) (rm : BitVec 3)
    (width : w = 16 ∨ w = 32 ∨ w = 64) (size : c.operand_size = w)
    (lock : c.lock_prefix_present = true) (md : In64BitMode z) :
    (adjustReg dec ip c rm).run z = (.error Prefix.ud,z) := by
  have rd := readGPR_run z (gprNumber c.rex_b4 c.rex_b3 rm) c.operand_size (by omega) (by omega) md
  cases dec
  · change (X86.Instructions.INC_GPRv_FFr0 ip c rm).run z = _
    unfold X86.Instructions.INC_GPRv_FFr0
    simp only [concatBits_gprNumber,lock,↓reduceIte]
    spec_bind_with rd
    rfl
  · change (X86.Instructions.DEC_GPRv_FFr1 ip c rm).run z = _
    unfold X86.Instructions.DEC_GPRv_FFr1
    simp only [concatBits_gprNumber,lock,↓reduceIte]
    spec_bind_with rd
    rfl

theorem adjustReg_run (dec : Bool) (ip : Addr) (rm : BitVec 3)
    (width : w = 16 ∨ w = 32 ∨ w = 64) (size : c.operand_size = w)
    (lock : c.lock_prefix_present = false) (md : In64BitMode z) :
    (adjustReg dec ip c rm).run z =
      let dst : Operand w := .reg (gprNumber c.rex_b4 c.rex_b3 rm)
      (.ok (),writeOutputs z dst (adjust dec z.RFLAGS (dst.read z)) 0 ip) := by
  cases dec
  · rcases width with rfl | wide
    · exact inc_r16_form z ip c rm md size lock
    · exact inc_r_form z ip c rm md w (wide.elim Or.inr Or.inl) size lock
  · rcases width with rfl | wide
    · exact dec_r16_form z ip c rm md size lock
    · exact dec_r_form z ip c rm md w (wide.elim Or.inr Or.inl) size lock

def regOutputs (s : BusCpu) (r : BitVec 5) (out : BitVec w × StatusFlags) (ip : Addr) : Regs :=
  ⟨out.2.store s.RFLAGS,ip,s.RIP,s.Branch_Taken,
    Vector.set s.GPR (gprIndex r) (mergeGPR w out.1 s.GPR[gprIndex r])⟩

theorem adjustReg_outputs (v : Prefix.Variant i s z) (dec : Bool) (k : Nat)
    (ip : Addr) (r : BitVec 5) (size : Nat) :
    let dst : Operand size := .reg r
    writeOutputs (afterFetches z k) dst
      (adjust dec (afterFetches z k).RFLAGS (dst.read (afterFetches z k))) 0 ip =
    (regOutputs s r (adjust dec s.RFLAGS (dst.read s)) ip).apply (afterFetches z k) := by
  have flags : (afterFetches z k).RFLAGS = s.RFLAGS := by obtain ⟨_,_,_,_,rfl⟩ := v; rfl
  simp only [writeOutputs,Operand.write,Operand.read,setFlags,regOutputs,Regs.apply,
    oracleSkip_zero,v.gpr,flags]
  obtain ⟨_,_,_,_,rfl⟩ := v
  rfl

end Kernel.Proofs.Direct.UserInstr.Branch
