import Kernel.Proofs.ProcRecoveryCheckFrame

namespace Kernel.Proofs.Direct.ProcRecovery.Check
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def big (m : Ram) (ph : Addr) :=
  condHolds 7 (cmpSpec (phFilesz m ph) (phMemsz m ph))

def empty (m : Ram) (ph : Addr) := phMemsz m ph == 0

def offsetBad (m : Ram) (ph size : Addr) :=
  condHolds 2 (subSpec size (phOff m ph)).2

def shortFile (m : Ram) (ph size : Addr) :=
  condHolds 7 (cmpSpec (phFilesz m ph) (size - phOff m ph))

def outside (m : Ram) (ph : Addr) :=
  condHolds 2 (cmpSpec (0xfffffffefe000000 + phVa m ph) 0xfffffffffe000000)

def overflow (m : Ram) (ph : Addr) :=
  condHolds 7 (cmpSpec (phMemsz m ph) (userMmapBase - phVa m ph))

def valid (m : Ram) (ph size : Addr) : Bool :=
  !(big m ph || empty m ph || offsetBad m ph size || shortFile m ph size ||
    outside m ph || overflow m ph)

theorem valid_iff (m : Ram) (ph size : Addr) :
    valid m ph size = true ↔ PhdrValid m ph size := by
  rw [← headerAccepted_iff]
  simp [valid,big,empty,offsetBad,shortFile,outside,overflow,HeaderAccepted,
    BitVec.and_self,testFlags_ZF,and_assoc]

def target (bad : Bool) (next : Addr) : Addr := if bad then 0x2062ac else next

structure Sizes (s ph n : Addr) (x y : View) : Prop extends Active s x y where
  di : y.regs[7] = ph
  si : y.regs[6] = n
  file : y.regs[8] = phFilesz x.ram ph
  len : y.regs[1] = phMemsz x.ram ph

structure Address (s ph limit : Addr) (x y : View) : Prop extends Active s x y where
  di : y.regs[7] = limit
  va : y.regs[6] = phVa x.ram ph
  len : y.regs[1] = phMemsz x.ram ph

variable {s ph size : Addr} {x y : View}

theorem start (h : Caller s ph size x) :
    Cert 7 x (fun y => Sizes s ph size x y ∧ y.pc = target (big x.ram ph) 0x206268) := by
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have file : memLoad (memStore x.ram s x.regs[5]) (ph + 32#64) 64 = phFilesz x.ram ph :=
    h.read 32 (by decide)
  have len : memLoad (memStore x.ram s x.regs[5]) (ph + 40#64) 64 = phMemsz x.ram ph :=
    h.read 40 (by decide)
  apply Cert.atPc h.pc
  direct_step ip206250
  · rw [off]; exact h.saved
  direct_step ip206251
  wide_step ip206254
  · rw [h.arg]; exact (h.field 32 (by decide)).1
  wide_step ip206258
  · rw [h.arg]; exact (h.field 40 (by decide)).1
  reg_step ip20625c with [off,h.arg,file,len]
  byte_step ip206263 with []
  direct_jcc ip206266 to 0x2062ac else 0x206268
  apply Cert.done
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_⟩
  · simp
  · intro j hj keep
    simp [scratch] at keep
    obtain ⟨na,nc,sp,bp,_,_,r8⟩ := keep
    simp [Ne.symm na,Ne.symm nc,Ne.symm sp,Ne.symm bp,Ne.symm r8]
  · rfl
  · simp [negEnoexec]
  · simpa using h.arg
  · simpa using h.len
  · simp
  · simp
  · rfl

theorem testSize (a : Sizes s ph size x y) (pc : y.pc = 0x206268) :
    Cert 2 y (fun z => Sizes s ph size x z ∧ z.pc = target (empty x.ram ph) 0x20626d) := by
  apply Cert.atPc pc
  reg_step ip206268 with [a.len]
  direct_jcc ip20626b to 0x2062ac else 0x20626d
  apply Cert.done
  refine ⟨⟨⟨a.sp,a.regs,a.mem,a.error⟩,a.di,a.si,a.file,a.len⟩,?_⟩
  have form (af : Bool) (u : Addr) : condHolds 4#4 (testSpec af u u) = (u == 0) :=
    Form.test_equal _ _
  simp [form,empty,target]

theorem fileBound (a : Sizes s ph (size - phOff x.ram ph) x y)
    (pc : y.pc = 0x206273) :
    Cert 2 y (fun z => Sizes s ph (size - phOff x.ram ph) x z ∧
      z.pc = target (shortFile x.ram ph size) 0x206278) := by
  apply Cert.atPc pc
  byte_step ip206273 with [a.file,a.si]
  direct_jcc ip206276 to 0x2062ac else 0x206278
  exact .done ⟨⟨⟨a.sp,a.regs,a.mem,a.error⟩,a.di,a.si,a.file,a.len⟩,rfl⟩

theorem addressBound (h : Caller s ph size x) (a : Sizes s ph (size - phOff x.ram ph) x y)
    (pc : y.pc = 0x206278) :
    Cert 5 y (fun z => Active s x z ∧ z.regs[6] = phVa x.ram ph ∧
      z.regs[1] = phMemsz x.ram ph ∧ z.pc = target (outside x.ram ph) 0x206292) := by
  have va : memLoad y.ram (ph + 16#64) 64 = phVa x.ram ph := by
    rw [a.mem]
    exact h.read 16 (by decide)
  apply Cert.atPc pc
  wide_step ip206278
  · rw [a.di]; exact (h.field 16 (by decide)).1
  reg_step ip20627c with [a.di,va]
  byte_step ip206286 with []
  byte_step ip206289 with []
  direct_jcc ip206290 to 0x2062ac else 0x206292
  apply Cert.done
  refine ⟨⟨?_,a.regs.trans ?_,a.mem,?_⟩,?_,?_,?_⟩
  · simpa using a.sp
  · intro j hj keep
    have si : 6 ≠ j := fun e => keep (by simp [scratch,e])
    have di : 7 ≠ j := fun e => keep (by simp [scratch,e])
    simp [si,di]
  · simpa using a.error
  · simp
  · simpa using a.len
  · simp [target,outside] <;> congr 5

theorem setLimit (a : Active s x y) (va : y.regs[6] = phVa x.ram ph)
    (len : y.regs[1] = phMemsz x.ram ph) (pc : y.pc = 0x206292) :
    Cert 1 y (fun z => Address s ph userMmapBase x z ∧ z.pc = 0x20629c) := by
  apply Cert.atPc pc
  byte_step ip206292 with []
  apply Cert.done
  refine ⟨⟨⟨?_,a.regs.trans ?_,a.mem,?_⟩,?_,?_,?_⟩,rfl⟩
  · simpa using a.sp
  · intro j hj keep
    have di : 7 ≠ j := fun e => keep (by simp [scratch,e])
    simp [di]
  · simpa using a.error
  · simp
  · simpa using va
  · simpa using len

theorem endBound (a : Address s ph (userMmapBase - phVa x.ram ph) x y)
    (pc : y.pc = 0x20629f) :
    Cert 2 y (fun z => Address s ph (userMmapBase - phVa x.ram ph) x z ∧
      z.pc = target (overflow x.ram ph) 0x2062a4) := by
  apply Cert.atPc pc
  byte_step ip20629f with []
  direct_jcc ip2062a2 to 0x2062ac else 0x2062a4
  apply Cert.done
  refine ⟨⟨⟨a.sp,a.regs,a.mem,a.error⟩,a.di,a.va,a.len⟩,?_⟩
  simp [target,overflow,a.len,a.di] <;> congr 5

end Kernel.Proofs.Direct.ProcRecovery.Check
