import Kernel.Proofs.FamilyVectorIOCopy
import Kernel.Proofs.PrepParamsBranches

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

def efault : Addr := 0xfffffffffffffff2

def pick (acc v : Addr) : Addr := if acc = 0 then v else acc

variable {t q n : Addr} {y w : View}

theorem test_js (af : Bool) (v : Addr) : condHolds 8 (testSpec af v v) = v.msb := by
  change (v &&& v).msb = v.msb
  rw [BitVec.and_self]

theorem test_nz {k : Nat} (af : Bool) (v : BitVec k) : condHolds 5 (testSpec af v v) = !(v == 0) := by
  change (!(v &&& v == 0)) = _
  rw [BitVec.and_self]

theorem test_z {k : Nat} (af : Bool) (v : BitVec k) : condHolds 4 (testSpec af v v) = (v == 0) := by
  change (v &&& v == 0) = _
  rw [BitVec.and_self]

theorem dec_nz (f : StatusFlags) (v : Addr) : condHolds 5 (decSpec f v).2 = !(v - 1 == 0) := by
  rw [condHolds_5]
  rfl

theorem merge_low (b : BitVec 8) (old : Addr) : (mergeGPR 8 b old).setWidth 8 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e : mergeGPR 8 b old = Runtime.setSlice old 0 8 b := rfl
  rw [BitVec.getLsbD_setWidth,e,getLsbD_setSlice _ _ _ _ _ (by omega)]
  simp [hi]

theorem merge_one : mergeGPR 8 (1#8) (0 : Addr) = 1 := by decide

theorem test_z4 {k : Nat} (af : Bool) (v : BitVec k) : condHolds 4#4 (testSpec af v v) = (v == 0) :=
  test_z af v

theorem test_nz4 {k : Nat} (af : Bool) (v : BitVec k) :
    condHolds 5#4 (testSpec af v v) = !(v == 0) :=
  test_nz af v

theorem cmp_z4 {k : Nat} (a b : BitVec k) : condHolds 4#4 (cmpSpec a b) = (a == b) := by
  change condHolds 4 (cmpSpec a b) = _
  rw [condHolds_4,cmpSpec_ZF]

theorem cmp_b4 {k : Nat} (a b : BitVec k) :
    condHolds 2#4 (cmpSpec a b) = decide (a.toNat < b.toNat) := rfl

theorem cmp_ae4 {k : Nat} (a b : BitVec k) :
    condHolds 3#4 (cmpSpec a b) = decide (b.toNat ≤ a.toNat) :=
  Direct.PrepParams.cmp_jae a b

theorem breg2 : (byteRegGpr 2#3).toNat = 2 := rfl

theorem copyCheck (pc : y.pc = 0x2028ff) :
    Cert 3 y (fun z => z.pc = (if y.regs[0] = 0 then 0x20290f else 0x20299f) ∧
      z.regs[12] = efault ∧ KeepsRegs [12] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip2028ff with [Form.signed32]
  slot_step VectorIO.ip202906 with []
  refine Cert.jcc32 VectorIO.ip202909 0x20299f 0x20290f (by decide +kernel) rfl (by decide) rfl
    (.done ?_)
  refine ⟨?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,test_nz]
    by_cases e : y.regs[0] = 0 <;> simp [e]
  · simp [efault]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem countCheck (pc : y.pc = 0x20290f) :
    Cert 2 y (fun z => z.pc = (if y.regs[3] = 0 then 0x20299c else 0x202918) ∧
      z.regs = y.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip20290f with []
  refine Cert.jcc32 VectorIO.ip202912 0x20299c 0x202918 (by decide +kernel) rfl (by decide) rfl
    (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,test_z]
  by_cases e : y.regs[3] = 0 <;> simp [e]

theorem noVectors (pc : y.pc = 0x20299c) :
    Cert 1 y (fun z => z.pc = 0x20299f ∧ z.regs[12] = 0 ∧ KeepsRegs [12] y.regs z.regs ∧
      z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip20299c with [Direct.Form.xor32X,xorSpec]
  all_goals try trivial
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem loopStart (pc : y.pc = 0x202918) (bp : y.regs[5] = t+368) :
    Cert 3 y (fun z => z.pc = 0x202930 ∧ z.regs[14] = t+72 ∧ z.regs[13] = 0 ∧
      KeepsRegs [13,14] y.regs z.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202918 with [Form.lea,bp,BitVec.add_assoc]
  slot_step VectorIO.ip20291f with [Direct.Form.xor32X,xorSpec]
  all_goals try trivial
  slot_step VectorIO.ip202922 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [bp,BitVec.add_assoc]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

structure Head (t q : Addr) (y : View) : Prop where
  pc : y.pc = 0x202930
  sp : y.regs[4] = t+64
  bp : y.regs[5] = t+368
  r14 : y.regs[14] = q+8

structure AtRead (t q : Addr) (y z : View) : Prop where
  pc : z.pc = 0x202520
  sp : z.regs[4] = t+56
  base : z.regs[2] = memLoad y.ram q 64
  len : z.regs[1] = memLoad y.ram (q+8) 64
  proc : z.regs[7] = y.regs[15]
  fd : z.regs[6] = memLoad y.ram (t+320) 64
  keep : KeepsRegs [1,2,4,6,7] y.regs z.regs
  mem : z.ram = memStore y.ram (t+56) (0x202943 : Addr)

theorem blockTest (pc : w.pc = 0x202943) :
    Cert 3 w (fun z => z.pc = (if w.regs[0] = 0x4000000000000000 then 0x202970 else 0x202952) ∧
      KeepsRegs [1] w.regs z.regs ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202943 with [Direct.Form.imm64]
  slot_step VectorIO.ip20294d with []
  refine Cert.jcc VectorIO.ip202950 0x202970 0x202952 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.cmp_je]
    by_cases e : w.regs[0] = 0x4000000000000000 <;> simp [e]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

theorem signTest (pc : w.pc = 0x202952) :
    Cert 2 w (fun z => z.pc = (if w.regs[0].msb then 0x202970 else 0x202957) ∧
      z.regs = w.regs ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202952 with []
  refine Cert.jcc VectorIO.ip202955 0x202970 0x202957 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,test_js]
  all_goals simp

theorem errorPick (pc : w.pc = 0x202970) :
    Cert 7 w (fun z => z.pc = 0x202993 ∧ z.regs[12] = pick w.regs[13] w.regs[0] ∧
      z.regs[1] = 1 ∧ z.regs[13] = w.regs[13] ∧ z.regs[4] = w.regs[4] ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202970 with []
  slot_step VectorIO.ip202973 with [Direct.Form.cmov64]
  slot_step VectorIO.ip202977 with []
  slot_step VectorIO.ip20297c with []
  slot_step VectorIO.ip20297e with []
  slot_step VectorIO.ip202981 with [Direct.Form.test8,Direct.Form.legacyByte,breg2]
  refine Cert.jcc VectorIO.ip202983 0x202993 0x202985 (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,test_z4,merge_low]
  · by_cases e : w.regs[13] = 0 <;>
      simp [StatusFlags.ofRFLAGS_store,test_nz4,cmovSpec,pick,e]
  all_goals simp

theorem finalPick (pc : w.pc = 0x202993) :
    Cert 3 w (fun z => z.pc = 0x20299f ∧
      z.regs[12] = (if w.regs[1].setWidth 32 = 2 then w.regs[13] else w.regs[12]) ∧
      z.regs[4] = w.regs[4] ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202993 with [Direct.Form.cmp32]
  slot_step VectorIO.ip202996 with [Direct.Form.cmov64]
  refine Cert.jump VectorIO.ip20299a 0x20299f (by decide) (by decide) rfl (.done ?_)
  refine ⟨rfl,?_,?_,rfl⟩
  · by_cases e : w.regs[1].setWidth 32 = 2 <;>
      simp [StatusFlags.ofRFLAGS_store,cmp_z4,cmovSpec,e]
  · simp

theorem okLow (pc : w.pc = 0x202957) (len : memLoad w.ram w.regs[14] 64 = n)
    (rd : Inside Inputs w.regs[14] 8) (lt : w.regs[0].toNat < n.toNat) :
    Cert 8 w (fun z => z.pc = 0x20296b ∧ z.regs[1] = 2 ∧ z.regs[13] = w.regs[13] + w.regs[0] ∧
      KeepsRegs [1,2,13] w.regs z.regs ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202957 with [Direct.Form.add64]
  slot_step VectorIO.ip20295a with []
  slot_step VectorIO.ip20295c with [Direct.Form.cmpRegMem64,Direct.Form.memCmp,
    Direct.PrepMap.Compare.regMem64]
  · simpa using rd
  slot_step VectorIO.ip20295f with [Direct.Form.setByte,Direct.PrepCert.Form.setByte,
    Direct.PrepParams.byteWrite]
  slot_step VectorIO.ip202962 with [Direct.Form.setByte,Direct.PrepCert.Form.setByte,
    Direct.PrepParams.byteWrite]
  slot_step VectorIO.ip202965 with [Direct.Form.add32,Direct.PrepMap.add32]
  slot_step VectorIO.ip202967 with [Direct.Form.test8,Direct.Form.legacyByte,breg2]
  refine Cert.jcc VectorIO.ip202969 0x202985 0x20296b (by decide) rfl (by decide) rfl (.done ?_)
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

theorem okHigh (pc : w.pc = 0x202957) (len : memLoad w.ram w.regs[14] 64 = n)
    (rd : Inside Inputs w.regs[14] 8) (ge : n.toNat ≤ w.regs[0].toNat) :
    Cert 8 w (fun z => z.pc = 0x202985 ∧ z.regs[13] = w.regs[13] + w.regs[0] ∧
      KeepsRegs [1,2,13] w.regs z.regs ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202957 with [Direct.Form.add64]
  slot_step VectorIO.ip20295a with []
  slot_step VectorIO.ip20295c with [Direct.Form.cmpRegMem64,Direct.Form.memCmp,
    Direct.PrepMap.Compare.regMem64]
  · simpa using rd
  slot_step VectorIO.ip20295f with [Direct.Form.setByte,Direct.PrepCert.Form.setByte,
    Direct.PrepParams.byteWrite]
  slot_step VectorIO.ip202962 with [Direct.Form.setByte,Direct.PrepCert.Form.setByte,
    Direct.PrepParams.byteWrite]
  slot_step VectorIO.ip202965 with [Direct.Form.add32,Direct.PrepMap.add32]
  slot_step VectorIO.ip202967 with [Direct.Form.test8,Direct.Form.legacyByte,breg2]
  refine Cert.jcc VectorIO.ip202969 0x202985 0x20296b (by decide) rfl (by decide) rfl (.done ?_)
  have high : decide (n.toNat ≤ w.regs[0].toNat) = true := by simp; omega
  refine ⟨?_,?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,cmp_ae4,test_nz4,merge_low,len,high,setccSpec]
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]

theorem advance (pc : w.pc = 0x202985) :
    Cert 3 w (fun z => z.pc = (if w.regs[3] - 1 = 0 then 0x20298e else 0x202930) ∧
      z.regs[14] = w.regs[14] + 16 ∧ z.regs[3] = w.regs[3] - 1 ∧
      KeepsRegs [3,14] w.regs z.regs ∧ z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip202985 with [Direct.Form.imm83,Direct.Form.immGroup,
    Direct.Form.ImmMode.code,Direct.Form.ImmMode.width,Direct.Form.ImmMode.word,
    Direct.Form.ImmMode.rm]
  slot_step VectorIO.ip202989 with [Direct.Form.dec64]
  refine Cert.jcc VectorIO.ip20298c 0x202930 0x20298e (by decide) rfl (by decide) rfl (.done ?_)
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,dec_nz]
    by_cases e : w.regs[3] - 1 = 0 <;> simp [e]
  · simp [addSpec]
  · simp [decSpec]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

theorem lastCount (pc : w.pc = 0x20298e) :
    Cert 1 w (fun z => z.pc = 0x202993 ∧ z.regs[1] = 2 ∧ KeepsRegs [1] w.regs z.regs ∧
      z.ram = w.ram) := by
  apply Cert.atPc pc
  slot_step VectorIO.ip20298e with []
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep]

end Kernel.Proofs.Direct.SlotModel.VectorIO
