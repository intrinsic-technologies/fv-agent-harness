import Kernel.Proofs.ProcRecoveryScanBoot

namespace Kernel.Proofs.Direct.ProcRecovery.Scan
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def zeroByte (v : BitVec 32) : BitVec 8 := if v = 0 then 1 else 0

def errors (s : Addr) (x : View) :=
  zeroByte (memLoad x.ram (s+96) 32) ||| x.regs[7].setWidth 8 |||
    zeroByte (memLoad x.ram (s+88) 32)

def aligned (high : Addr) := (high+0xfff) &&& 0xfffffffffffff000

structure Flags (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x20615e
  count : y.regs[1].setWidth 8 = zeroByte (memLoad x.ram (s+96) 32)
  found : y.regs[2].setWidth 8 = zeroByte (memLoad x.ram (s+88) 32)
  regs : KeepsRegs [1,2] x.regs y.regs
  mem : y.ram = x.ram

structure Decision (s info : Addr) (x y : View) : Prop where
  pc : y.pc = if errors s x &&& 1#8 = 0 then 0x206187 else 0x206198
  sp : y.regs[4] = s+32
  bp : y.regs[5] = s+144
  error : y.regs[3] = negEnoexec
  dest : y.regs[0] = info
  brk : y.regs[6] = aligned (memLoad x.ram (s+80) 64)
  count : y.regs[14] = memLoad x.ram (s+40) 64
  mem : y.ram = x.ram

variable {s src info entry : Addr} {x y : View} {n : BitVec 16} {a : Acc} {bad : Bool}

theorem zero_eq (v : BitVec 32) :
    setccSpec (condHolds 4#4 (cmpSpec v 0#32)) = zeroByte v := by
  change setccSpec (condHolds 4 (cmpSpec v 0)) = _
  simp only [zeroByte,setccSpec,condHolds_4,cmpSpec_ZF,beq_iff_eq]

theorem flags (st : Inside Inputs s 160) (a : End s info bad x) :
    Cert 4 x (Flags s x) := by
  apply Cert.atPc a.pc
  reg_step ip206150 with [ProcessRun.cmpDword,a.bp,BitVec.add_assoc]
  · exact st.sub 96 4 (by decide)
  reg_step ip206154 with [PrepCert.Form.setByte,PrepParams.byteWrite,zero_eq]
  reg_step ip206157 with [ProcessRun.cmpDword,a.bp,BitVec.add_assoc]
  · exact st.sub 88 4 (by decide)
  reg_step ip20615b with [PrepCert.Form.setByte,PrepParams.byteWrite,zero_eq]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [setWidth8_mergeGPR8]
  · simp [setWidth8_mergeGPR8]
  · intro j hj free
    simp at free
    simp [Ne.symm free.1,Ne.symm free.2]

theorem decideExit (st : Inside Inputs s 160) (a : End s info bad x) (f : Flags s x y) :
    Cert 9 y (Decision s info x) := by
  have bp := (f.regs 5 (by decide) (by decide)).trans a.bp
  have di := f.regs 7 (by decide) (by decide)
  apply Cert.atPc f.pc
  wide_step ip20615e
  · simp [bp,BitVec.add_assoc]; exact st.sub 80 8 (by decide)
  reg_step ip206162 with [bp,BitVec.add_assoc]
  reg_step ip206169 with [UserAlloc.and64Imm32,UserAlloc.and_value]
  reg_step ip206170 with [PrepCert.Form.orBytesX,PrepParams.byteAlu,f.count,di]
  reg_step ip206173 with [PrepCert.Form.orBytes,PrepParams.byteAlu,f.found,setWidth8_mergeGPR8]
  wide_step ip206175
  · simp [bp,BitVec.add_assoc]; exact st.sub 40 8 (by decide)
  direct_jump ip206179 to 0x206182
  reg_step ip206182 with [PrepCert.Form.testByte,setWidth8_mergeGPR8]
  direct_jcc ip206185 to 0x206198 else 0x206187
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,f.mem⟩
  · change (if (!(errors s x &&& 1#8 == 0#8)) then _ else _) = _
    simp
  · simpa using (f.regs 4 (by decide) (by decide)).trans a.sp
  · simpa using bp
  · simpa using (f.regs 3 (by decide) (by decide)).trans a.error
  · simpa using (f.regs 0 (by decide) (by decide)).trans a.dest
  · simp [aligned,f.mem]
  · simp [bp,BitVec.add_assoc,f.mem]

theorem decision (st : Inside Inputs s 160) (a : End s info bad x) :
    Cert 13 x (Decision s info x) :=
  (flags st a).bind (m := 9) fun _ f => decideExit st a f

theorem errors_eq (a : End s info bad x) :
    errors s x &&& 1#8 = 0 ↔
      memLoad x.ram (s+96) 32 ≠ 0 ∧ x.regs[7].setWidth 8 = 0 ∧ memLoad x.ram (s+88) 32 ≠ 0 := by
  apply validate_ok_flag_iff
  rw [a.dil]
  cases bad <;> decide

theorem Complete.accept (c : Complete s src info entry n a x) : errors s x &&& 1#8 = 0 := by
  have small := c.table.2.1
  have bound := c.bounds.count
  have nz := (c.bounds.success c.hit).1
  refine (errors_eq c.exit).mpr ⟨?_,c.exit.dil,?_⟩
  · rw [c.values.loads]
    intro zero
    have eq := congrArg BitVec.toNat zero
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at eq
    change a.loads = 0 at eq
    omega
  · rw [c.values.low,c.hit]
    decide

end Kernel.Proofs.Direct.ProcRecovery.Scan
