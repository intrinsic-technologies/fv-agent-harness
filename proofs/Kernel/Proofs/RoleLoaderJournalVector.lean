import Kernel.Proofs.RoleLoaderJournalFx
import Kernel.Proofs.RoleLoaderVector
import Kernel.Proofs.RoleLoaderArgStore
import Kernel.Proofs.RoleLoaderString
import Kernel.Proofs.RoleLoaderStringSites
import Kernel.Proofs.RoleLoaderVectorSites

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {i : Fin 16} {r : Role}

theorem string_call (pc : x.pc = 0x201768) (regs : StackRegs i 0x123fef0 x)
    (args : BootArgs r x.ram) :
    GuardCert 9 x (fun y => StackCopy i 0x103fefff0 0x210b20 (bump (r.nameSize+1)) 0x201797 y ∧
      y.regs[14] = 0x103fefff0 ∧ y.ram = memStore x.ram 0x123fef8 0x201797#64) := by
  have push : x.regs[4]-8#64 = 0x123fef8#64 := regs.push
  have size : memLoad x.ram 0x210b18#64 64 = bump (r.nameSize+1) := args.len
  apply GuardCert.atPc pc
  refine GuardCert.load64Rip ip201768 0x210b18 0x20176f (by decide +kernel) (by decide) rfl ?_ ?_
  all_goals try direct_wide
  · direct_guard [size,push]
  journal_reg_step ip20176f with [size,push]
  journal_reg_step ip201779 with [Form.sub64,UserMap.sub64,UserMap.sub_value,size,push]
  journal_reg_step ip20177c with [size,push]
  journal_reg_step ip201783 with [Form.imm83,Form.immGroup,Form.ImmMode.code,Form.ImmMode.width,
    Form.ImmMode.word,Form.ImmMode.rm,Form.ImmMode.reg,Form.ImmMode.byte,byteRegGpr,
    Form.sub_value,Form.mul_value,UserMap.and_value,Form.immXor_value,size,push]
  journal_direct_step ip201787 with [size,push]
  journal_direct_step ip20178c with [size,push]
  journal_direct_step ip20178f with [size,push]
  journal_direct_call ip201792 to 0x205b90 return 0x201797 with [regs.sp]
  · direct_guard [size,push]
  rw [push]
  apply GuardCert.done
  refine ⟨⟨rfl,by simp,by simpa using regs.bp,by simpa using regs.bx,
    ?_,by simp,by simp,by simpa using regs.bx,word64_at _ _ _⟩,?_,rfl⟩
  all_goals simp <;> exact name_address r

theorem string_back (pc : x.pc = 0x201797) (ok : x.regs[0] = 0) :
    GuardCert 2 x (fun y => y.pc = 0x201881 ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc pc
  journal_reg_step ip201797 with [ok]
  journal_direct_jcc32 ip20179a to 0x201881 else 0x2017a0
  exact .done ⟨rfl,rfl,rfl⟩

theorem vec_first (pc : x.pc = 0x201881) (regs : VecRegs i x) (a : BootArgs r x.ram) :
    GuardCert 9 x (fun y => ArgLoop i y ∧ y.ram = memStore x.ram 0x211c20 1#64) := by
  have argc : memLoad x.ram 0x210b10#64 32 = 1#32 := a.argc
  have envc : memLoad x.ram 0x210b14#64 32 = 0#32 := a.envc
  apply GuardCert.atPc pc
  journal_direct_step ip201881 with [argc,envc]
  · direct_guard [argc,envc]
  journal_direct_step ip201887 with [argc,envc]
  · direct_guard [argc,envc]
  journal_reg_step ip20188d with [Form.add32,PrepMap.add32,argc,envc]
  refine GuardCert.store64Rip ip20188f 0x211c20 0x201896 (by decide +kernel) (by decide) rfl ?_ ⟨by decide,by decide⟩ ?_
  all_goals try direct_wide
  · direct_guard [argc,envc]
  journal_reg_step ip201896 with [argc,envc]
  journal_direct_jcc ip201899 to 0x2018cf else 0x20189b
  journal_reg_step ip20189b with [argc]
  journal_direct_step ip2018a3 with [argc]
  journal_direct_step ip2018a5 with [argc]
  apply GuardCert.done
  refine ⟨⟨⟨⟨by simpa using regs.sp,by simpa using regs.bp,by simpa using regs.bx⟩,
    by simpa using regs.ptr⟩,rfl,by simp,by simp,by simp [Form.xor_self],by simp,?_⟩,rfl⟩
  exact (read_past x.ram 0x211c20 1#64 0x211b20 64 (by decide)).trans a.offset

theorem vec_item (h : ArgLoop i x) :
    GuardCert 6 x (fun y => ArgDone i y ∧ y.ram = memStore x.ram 0x211c28 0x103fefff0#64) := by
  have zero : x.regs[6] = 0#64 := h.index
  have addr : x.regs[14] = 0x103fefff0#64 := h.ptr
  have endp : x.regs[1] = 8#64 := h.size
  have offset : memLoad x.ram 0x211b20#64 64 = 0#64 := h.offset
  apply GuardCert.atPc h.pc
  journal_read_step ip2018b0 with [zero,addr,endp,offset,Form.add_value]
  · direct_guard [zero,addr,endp,offset,Form.add_value]
  journal_reg_step ip2018b7 with [zero,addr,endp,offset,Form.add_value]
  journal_wide_step ip2018ba with [zero,addr,endp,offset,Form.add_value]
  · direct_guard [zero,addr,endp,offset,Form.add_value]
  journal_direct_step ip2018c1 with [zero,addr,endp,offset,Form.add_value]
  journal_byte_step ip2018c5 with [zero,addr,endp,offset,Form.add_value]
  journal_direct_jcc ip2018c8 to 0x2018b0 else 0x2018ca
  apply GuardCert.done
  exact ⟨⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,
    by simpa using h.ptr⟩,rfl,by simpa using h.argc,by simpa using h.total⟩,rfl⟩

theorem vec_terminator (h : ArgDone i x) :
    GuardCert 6 x (fun y => VecTail i y ∧ y.ram = memStore x.ram 0x211c30 0#64) := by
  have argc : x.regs[0] = 1#64 := h.argc
  have total : x.regs[2] = 1#64 := h.total
  apply GuardCert.atPc h.pc
  journal_reg_step ip2018ca with [Form.lea32,PrepMap.lea32,leaSpec,argc,total]
  refine jump ip2018cd 0x2018d4 (by decide +kernel) (by decide) rfl ?_
  journal_reg_step ip2018d4 with [argc,total]
  journal_direct_step ip2018d6 with [argc,total]
  · direct_guard [argc,total]
  journal_reg_step ip2018e2 with [Form.cmpReg32,PrepMap.cmpReg32,argc,total]
  journal_direct_jcc ip2018e4 to 0x20190d else 0x2018e6
  apply GuardCert.done
  exact ⟨⟨⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,
    by simpa using h.ptr⟩,rfl,by simp⟩,rfl⟩

theorem vec_argv (pc : x.pc = 0x201881) (regs : VecRegs i x) (a : BootArgs r x.ram) :
    GuardCert 21 x (fun y => VecTail i y ∧ y.ram = vecArgv x.ram) := by
  refine (vec_first pc regs a).bind (m := 12) ?_
  rintro y ⟨head,first⟩
  refine (vec_item head).bind (m := 6) ?_
  rintro z ⟨done,second⟩
  refine (vec_terminator done).weaken ?_
  rintro t ⟨last,third⟩
  exact ⟨last,by rw [third,second,first]; rfl⟩

theorem vec_nulls (h : VecTail i x) :
    GuardCert 8 x (fun y => y.pc = 0x20193f ∧ VecRegs i y ∧ y.regs[1] = 6 ∧ y.ram = vecZeros x.ram) := by
  have count : x.regs[1] = 2#64 := h.count
  apply GuardCert.atPc h.pc
  journal_reg_step ip20190d with [Form.lea32,PrepMap.lea32,leaSpec,count]
  journal_reg_step ip201910 with [Form.lea32,PrepMap.lea32,leaSpec,count]
  journal_reg_step ip201913 with [count]
  journal_direct_step ip201915 with [count]
  · direct_guard [count]
  journal_reg_step ip201921 with [Form.lea32,PrepMap.lea32,leaSpec,count]
  journal_direct_step ip201924 with [count]
  · direct_guard [count]
  journal_reg_step ip201930 with [Form.imm83,Form.immGroup,Form.ImmMode.code,Form.ImmMode.width,
    Form.ImmMode.word,Form.ImmMode.rm,Form.ImmMode.reg,Form.ImmMode.byte,byteRegGpr,
    Form.sub_value,Form.mul_value,UserMap.and_value,Form.immXor_value,count]
  journal_direct_step ip201933 with [count]
  · direct_guard [count]
  apply GuardCert.done
  exact ⟨rfl,⟨⟨by simpa using h.sp,by simpa using h.bp,by simpa using h.bx⟩,
    by simpa using h.ptr⟩,by simp,rfl⟩

theorem vec_call (pc : x.pc = 0x20193f) (regs : VecRegs i x) (size : x.regs[1] = 6) :
    GuardCert 8 x (fun y => StackCopy i 0x103feffc0 0x211c20 48 0x20195e y ∧ y.ram = vecPush x.ram) := by
  have count : x.regs[1] = 6#64 := size
  have ptr : x.regs[14] = 0x103fefff0#64 := regs.ptr
  have save : x.regs[5]+0xffffffffffffffd0#64 = 0x123ff10#64 := by rw [regs.bp]; decide
  have push : x.regs[4]-8#64 = 0x123fef8#64 := regs.toStackRegs.push
  apply GuardCert.atPc pc
  journal_wide_step ip20193f with []
  journal_reg_step ip201943 with [Form.sub64,UserMap.sub64,UserMap.sub_value,count,ptr,vec_length,save,push]
  journal_reg_step ip201946 with [Form.imm83,Form.immGroup,Form.ImmMode.code,Form.ImmMode.width,
    Form.ImmMode.word,Form.ImmMode.rm,Form.ImmMode.reg,Form.ImmMode.byte,byteRegGpr,
    Form.sub_value,Form.mul_value,UserMap.and_value,Form.immXor_value,count,ptr,vec_length,save,push]
  journal_direct_step ip20194a with [count,ptr,vec_length,save,push]
  journal_direct_step ip20194f with [count,ptr,vec_length,save,push]
  journal_wide_step ip201952 with [save]
  · direct_guard [count,ptr,vec_length,save,push]
  journal_direct_step ip201956 with [count,ptr,vec_length,save,push]
  journal_direct_call ip201959 to 0x205b90 return 0x20195e with [regs.sp]
  · direct_guard [count,ptr,vec_length,save,push]
  rw [push,save]
  apply GuardCert.done
  exact ⟨⟨rfl,by simp,by simpa using regs.bp,by simpa using regs.bx,
    by simp,by simp,by simp,by simpa using regs.bx,word64_at _ _ _⟩,rfl⟩

theorem vector_call (pc : x.pc = 0x201881) (regs : VecRegs i x) (a : BootArgs r x.ram) :
    GuardCert 37 x (fun y => StackCopy i 0x103feffc0 0x211c20 48 0x20195e y ∧ y.ram = vecRam x.ram) := by
  refine (vec_argv pc regs a).bind (m := 16) ?_
  rintro y ⟨tail,argv⟩
  refine (vec_nulls tail).bind (m := 8) ?_
  rintro z ⟨ip,live,size,zeros⟩
  refine (vec_call ip live size).weaken ?_
  rintro t ⟨call,mem⟩
  exact ⟨call,by rw [mem,zeros,argv]; rfl⟩

end Kernel.Proofs.Direct.RoleLoader.Journal
