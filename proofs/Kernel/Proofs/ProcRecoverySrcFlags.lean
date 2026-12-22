import Kernel.Proofs.ProcRecoverySrcStack
import Kernel.Proofs.PrepParamsByteRegs
import Kernel.Proofs.UserMapRunRegs
import Kernel.Proofs.BranchJump

namespace Kernel.Proofs.Direct.ProcRecovery.Source
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem ip2061bf : Site 0x2061bf (UserMap.sub64 0x48 0xf0) :=
  ⟨UserMap.sub64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2061c2 : Site 0x2061c2 (PrepCert.Form.setByteX 0x41 2 0xc1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByteX_raw 0x41 2 0xc1 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2061c6 : Site 0x2061c6 (Form.cmp64 0x48 0xc8) :=
  ⟨Form.cmp64_ok _ _ (by unfold RexWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2061c9 : Site 0x2061c9 (PrepCert.Form.setByteX 0x41 2 0xc0) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByteX_raw 0x41 2 0xc0 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2061dc : Site 0x2061dc (PrepCert.Form.testBytesX 0x45 0xc0) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw 0x45 0xc0 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2061f1 : Site 0x2061f1 (PrepCert.Form.setByte 4 0xc1) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.setByte_raw 4 0xc1 rfl (by decide)),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2061f4 : Site 0x2061f4 (Form.lea 0x48 0 (.abs (some 1) 3 0xfffffff8)) :=
  ⟨Form.lea_ok _ _ _ (by unfold RexWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem ip2061fc : Site 0x2061fc (Form.jmp8 0x3b) :=
  ⟨Form.jmp8_ok _,Form.jmp8_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip206205 : Site 0x206205 (PrepCert.Form.testBytesX 0x45 0xc0) :=
  ⟨PrepParams.RegStep.direct (PrepCert.Form.testBytesX_raw 0x45 0xc0 (by unfold RexPrefix; decide) rfl),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

def borrow (size off : Addr) := setccSpec (condHolds 2 (subSpec size off).2)
def short (size off len : Addr) := setccSpec (condHolds 2 (cmpSpec (size-off) len))

theorem inBounds (size off len : Addr) :
    short size off len ||| borrow size off = 0 ↔ off.toNat + len.toNat ≤ size.toNat := by
  simp only [short,borrow,setccSpec,condHolds_2,cmpSpec_CF,subSpec_CF,decide_eq_true_eq]
  rw [oob_flag_or_eq_zero_iff]
  omega

structure Compared (s src off : Addr) (n : Nat) (x y : View) : Prop where
  ip : y.pc = 0x2061cd
  sp : y.regs[4] = s
  regs : KeepsRegs [0,4,5,8,9] x.regs y.regs
  mem : y.ram = pushed s x
  r8 : y.regs[8].setWidth 8 = short (elfSrcSize x.ram src) off (bump n)
  r9 : y.regs[9].setWidth 8 = borrow (elfSrcSize x.ram src) off

variable {s src off : Addr} {n : Nat} {x y : View}

theorem compare (h : Caller s src off n x) (e : Entered s src x y) :
    Cert 4 y (Compared s src off n x) := by
  have si := (e.regs 6 (by decide) (by decide)).trans h.si
  have cx := (e.regs 1 (by decide) (by decide)).trans h.cx
  apply Cert.atPc e.pc
  reg_step ip2061bf with [UserMap.sub64,UserMap.sub_value,e.ax,si]
  reg_step ip2061c2 with [PrepCert.Form.setByteX,PrepParams.byteWrite]
  byte_step ip2061c6 with [cx]
  reg_step ip2061c9 with [PrepCert.Form.setByteX,PrepParams.byteWrite]
  apply Cert.done
  refine ⟨rfl,?_,?_,e.mem,?_,?_⟩
  · simpa using e.sp
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,f⟩ := keep
    simp [Ne.symm a,Ne.symm d,Ne.symm f]
    exact e.regs j hj (by simp [a,b,c])
  · simp [setWidth8_mergeGPR8,short]
  · simp [setWidth8_mergeGPR8,borrow]

theorem status (a b : Addr) :
    (mergeGPR 8 (setccSpec (condHolds 4 (cmpSpec a b))) 0 <<< 3) + 0xfffffffffffffff8 =
      if a = b then 0 else negEnoexec := by
  rw [condHolds_4,cmpSpec_ZF]
  by_cases e : a = b
  · rw [ite_eq_left e,beq_iff_eq.mpr e]; decide
  · rw [ite_eq_right e,beq_eq_false_iff_ne.mpr e]; decide

structure ReadStatus (s : Addr) (x y : View) : Prop where
  pc : y.pc = 0x206239
  sp : y.regs[4] = s
  ax : y.regs[0] = if x.regs[0] = x.regs[3] then 0 else negEnoexec
  regs : KeepsRegs [0,1] x.regs y.regs
  mem : y.ram = x.ram

theorem readStatus (pc : x.pc = 0x2061ec) (sp : x.regs[4] = s) :
    Cert 5 x (ReadStatus s x) := by
  apply Cert.atPc pc
  direct_step ip2061ec
  byte_step ip2061ee with [Form.xor_self]
  reg_step ip2061f1 with [PrepCert.Form.setByte,PrepParams.byteWrite]
  byte_step ip2061f4 with []
  direct_jump ip2061fc to 0x206239
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simpa using sp
  · simpa using status x.regs[0] x.regs[3]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

end Kernel.Proofs.Direct.ProcRecovery.Source
