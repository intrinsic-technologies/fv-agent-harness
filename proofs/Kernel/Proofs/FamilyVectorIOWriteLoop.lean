import Kernel.Proofs.FamilyVectorIOWriteCopy
import Kernel.Proofs.FamilyVectorIOCopy
import Kernel.Proofs.PrepParamsBranches
import Kernel.Proofs.FamilyVectorIOLoop

namespace Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

variable {t q n : Addr} {y w : View}

theorem copyCheck (pc : y.pc = 0x2029ff) :
    Cert 3 y (fun z => z.pc = (if y.regs[0] = 0 then 0x202a0f else 0x202a9f) ∧
      z.regs[12] = efault ∧ KeepsRegs [12] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip2029ff with [Form.signed32]
  slot_step VectorIO.ip202a06 with []
  refine Cert.jcc32 VectorIO.ip202a09 0x202a9f 0x202a0f (by decide +kernel) rfl (by decide) rfl
    (.done ?_)
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,test_nz]
    by_cases e : y.regs[0] = 0 <;> simp [e]
  · simp [efault]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem countCheck (pc : y.pc = 0x202a0f) :
    Cert 2 y (fun z => z.pc = (if y.regs[3] = 0 then 0x202a9c else 0x202a18) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a0f with []
  refine Cert.jcc32 VectorIO.ip202a12 0x202a9c 0x202a18 (by decide +kernel) rfl (by decide) rfl
    (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,test_z]
  by_cases e : y.regs[3] = 0 <;> simp [e]

theorem noVectors (pc : y.pc = 0x202a9c) :
    Cert 1 y (fun z => z.pc = 0x202a9f ∧ z.regs[12] = 0 ∧ KeepsRegs [12] y.regs z.regs ∧
      z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a9c with [Direct.Form.xor32X,xorSpec]
  all_goals try trivial
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem loopStart (pc : y.pc = 0x202a18) (bp : y.regs[5] = t+368) :
    Cert 3 y (fun z => z.pc = 0x202a30 ∧ z.regs[14] = t+72 ∧ z.regs[13] = 0 ∧
      KeepsRegs [13,14] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a18 with [Form.lea,bp,BitVec.add_assoc]
  slot_step VectorIO.ip202a1f with [Direct.Form.xor32X,xorSpec]
  all_goals try trivial
  slot_step VectorIO.ip202a22 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [bp,BitVec.add_assoc]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

structure Head (t q : Addr) (y : View) : Prop where
  pc : y.pc = 0x202a30
  sp : y.regs[4] = t+64
  bp : y.regs[5] = t+368
  r14 : y.regs[14] = q+8

structure AtWrite (t q : Addr) (y z : View) : Prop where
  pc : z.pc = 0x202720
  sp : z.regs[4] = t+56
  base : z.regs[2] = memLoad y.ram q 64
  len : z.regs[1] = memLoad y.ram (q+8) 64
  proc : z.regs[7] = y.regs[15]
  fd : z.regs[6] = memLoad y.ram (t+320) 64
  keep : KeepsRegs [1,2,4,6,7] y.regs z.regs
  mem : z.ram = memStore y.ram (t+56) (0x202a43 : Addr)

theorem blockTest (pc : w.pc = 0x202a43) :
    Cert 3 w (fun z => z.pc = (if w.regs[0] = 0x4000000000000000 then 0x202a70 else 0x202a52) ∧
      KeepsRegs [1] w.regs z.regs ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a43 with [Direct.Form.imm64]
  slot_step VectorIO.ip202a4d with []
  refine Cert.jcc VectorIO.ip202a50 0x202a70 0x202a52 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je]
    by_cases e : w.regs[0] = 0x4000000000000000 <;> simp [e]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem signTest (pc : w.pc = 0x202a52) :
    Cert 2 w (fun z => z.pc = (if w.regs[0].msb then 0x202a70 else 0x202a57) ∧
      z.regs = w.regs ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a52 with []
  refine Cert.jcc VectorIO.ip202a55 0x202a70 0x202a57 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,test_js]
  all_goals simp

theorem errorPick (pc : w.pc = 0x202a70) :
    Cert 7 w (fun z => z.pc = 0x202a93 ∧ z.regs[12] = pick w.regs[13] w.regs[0] ∧
      z.regs[1] = 1 ∧ z.regs[13] = w.regs[13] ∧ z.regs[4] = w.regs[4] ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a70 with []
  slot_step VectorIO.ip202a73 with [Direct.Form.cmov64]
  slot_step VectorIO.ip202a77 with []
  slot_step VectorIO.ip202a7c with []
  slot_step VectorIO.ip202a7e with []
  slot_step VectorIO.ip202a81 with [Direct.Form.test8,Direct.Form.legacyByte,breg2]
  refine Cert.jcc VectorIO.ip202a83 0x202a93 0x202a85 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,test_z4,merge_low]
  · by_cases e : w.regs[13] = 0 <;>
      simp [StatusFlags.ofRFLAGS_store,test_nz4,cmovSpec,pick,e]
  all_goals simp

theorem finalPick (pc : w.pc = 0x202a93) :
    Cert 3 w (fun z => z.pc = 0x202a9f ∧
      z.regs[12] = (if w.regs[1].setWidth 32 = 2 then w.regs[13] else w.regs[12]) ∧
      z.regs[4] = w.regs[4] ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a93 with [Direct.Form.cmp32]
  slot_step VectorIO.ip202a96 with [Direct.Form.cmov64]
  refine Cert.jump VectorIO.ip202a9a 0x202a9f (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,?_,?_,rfl⟩
  · by_cases e : w.regs[1].setWidth 32 = 2 <;>
      simp [StatusFlags.ofRFLAGS_store,cmp_z4,cmovSpec,e]
  · simp

theorem okLow (pc : w.pc = 0x202a57) (len : memLoad w.ram w.regs[14] 64 = n)
    (rd : Inside Inputs w.regs[14] 8) (lt : w.regs[0].toNat < n.toNat) :
    Cert 8 w (fun z => z.pc = 0x202a6b ∧ z.regs[1] = 2 ∧ z.regs[13] = w.regs[13] + w.regs[0] ∧
      KeepsRegs [1,2,13] w.regs z.regs ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a57 with [Direct.Form.add64]
  slot_step VectorIO.ip202a5a with []
  slot_step VectorIO.ip202a5c with [Direct.Form.cmpRegMem64,Direct.Form.memCmp,
    Direct.PrepMap.Compare.regMem64]
  · simpa using rd
  slot_step VectorIO.ip202a5f with [Direct.Form.setByte,Direct.PrepCert.Form.setByte,
    Direct.PrepParams.byteWrite]
  slot_step VectorIO.ip202a62 with [Direct.Form.setByte,Direct.PrepCert.Form.setByte,
    Direct.PrepParams.byteWrite]
  slot_step VectorIO.ip202a65 with [Direct.Form.add32,Direct.PrepMap.add32]
  slot_step VectorIO.ip202a67 with [Direct.Form.test8,Direct.Form.legacyByte,breg2]
  refine Cert.jcc VectorIO.ip202a69 0x202a85 0x202a6b (by decide) rfl (by decide) rfl (.done ?_)
  have ge : decide (n.toNat ≤ w.regs[0].toNat) = false := by simp; omega
  have below : decide (w.regs[0].toNat < n.toNat) = true := by simp; omega
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,cmp_b4,cmp_ae4,test_nz4,merge_low,len,ge,below,setccSpec]
  · simp [StatusFlags.ofRFLAGS_store,cmp_b4,len,below,merge_one,setccSpec]
    all_goals decide
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem okHigh (pc : w.pc = 0x202a57) (len : memLoad w.ram w.regs[14] 64 = n)
    (rd : Inside Inputs w.regs[14] 8) (ge : n.toNat ≤ w.regs[0].toNat) :
    Cert 8 w (fun z => z.pc = 0x202a85 ∧ z.regs[13] = w.regs[13] + w.regs[0] ∧
      KeepsRegs [1,2,13] w.regs z.regs ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a57 with [Direct.Form.add64]
  slot_step VectorIO.ip202a5a with []
  slot_step VectorIO.ip202a5c with [Direct.Form.cmpRegMem64,Direct.Form.memCmp,
    Direct.PrepMap.Compare.regMem64]
  · simpa using rd
  slot_step VectorIO.ip202a5f with [Direct.Form.setByte,Direct.PrepCert.Form.setByte,
    Direct.PrepParams.byteWrite]
  slot_step VectorIO.ip202a62 with [Direct.Form.setByte,Direct.PrepCert.Form.setByte,
    Direct.PrepParams.byteWrite]
  slot_step VectorIO.ip202a65 with [Direct.Form.add32,Direct.PrepMap.add32]
  slot_step VectorIO.ip202a67 with [Direct.Form.test8,Direct.Form.legacyByte,breg2]
  refine Cert.jcc VectorIO.ip202a69 0x202a85 0x202a6b (by decide) rfl (by decide) rfl (.done ?_)
  have high : decide (n.toNat ≤ w.regs[0].toNat) = true := by simp; omega
  refine ⟨?_,?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,cmp_ae4,test_nz4,merge_low,len,high,setccSpec]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem advance (pc : w.pc = 0x202a85) :
    Cert 3 w (fun z => z.pc = (if w.regs[3] - 1 = 0 then 0x202a8e else 0x202a30) ∧
      z.regs[14] = w.regs[14] + 16 ∧ z.regs[3] = w.regs[3] - 1 ∧
      KeepsRegs [3,14] w.regs z.regs ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a85 with [Direct.Form.imm83,Direct.Form.immGroup,
    Direct.Form.ImmMode.code,Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,
    Direct.Form.ImmMode.rm]
  slot_step VectorIO.ip202a89 with [Direct.Form.dec64]
  refine Cert.jcc VectorIO.ip202a8c 0x202a30 0x202a8e (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,dec_nz]
    by_cases e : w.regs[3] - 1 = 0 <;> simp [e]
  · simp [addSpec]
  · simp [decSpec]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem lastCount (pc : w.pc = 0x202a8e) :
    Cert 1 w (fun z => z.pc = 0x202a93 ∧ z.regs[1] = 2 ∧ KeepsRegs [1] w.regs z.regs ∧
      z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202a8e with []
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

end Kernel.Proofs.Direct.SlotModel.VectorIO.Writev
