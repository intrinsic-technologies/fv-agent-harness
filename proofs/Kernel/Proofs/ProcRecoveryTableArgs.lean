import Kernel.Proofs.ProcRecoveryTableRead
import Kernel.Proofs.ProcRecoverySrcStack
import Kernel.Proofs.ProcRecoveryCountForms
import Kernel.Proofs.ProcRecoveryRegs
import Kernel.Proofs.UserMapRunRegs

namespace Kernel.Proofs.Direct.ProcRecovery.Table
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

structure Descriptor (s src : Addr) : Prop where
  afterSp : s.toNat + 32 ≤ src.toNat
  fits : src.toNat + 24 ≤ 0x123fff8

structure Called (s src off : Addr) (ph : BitVec 16) (x y : View) : Prop where
  caller : Source.Caller s src off (56*ph.toNat) y
  regs : KeepsRegs [1,2,4,6,7] x.regs y.regs
  mem : y.ram = memStore x.ram (s+24) (0x20602d : Addr)

variable {s src off : Addr} {ph : BitVec 16} {x y : View}

theorem args (h : Stack s x) (d : Descriptor s src) (pc : x.pc = 0x206016)
    (r15 : x.regs[15] = src) (r14 : x.regs[14] = ph.setWidth 64)
    (ax : x.regs[0] = off) (lo : 1 ≤ ph.toNat) (hi : ph.toNat ≤ 16) :
    Cert 6 x (Called s src off ph x) := by
  apply Cert.atPc pc
  reg_step ip206016 with [imul32Imm8X,UserMap.imul_value,r14]
  reg_step ip20601a with [movzx16]
  direct_step ip20601d
  direct_step ip206022
  direct_step ip206025
  direct_call ip206028 to 0x2061b0 return 0x20602d
  · rw [h.slot]; exact h.store
  apply Cert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,h.low,h.high,d.afterSp,d.fits,by omega,by omega⟩,?_,?_⟩
  · simp [h.slot]
  · simp [h.slot,word64_at]
  · simpa using r15
  · simpa using ax
  · simp [elfPhdrsAddr]
  · simpa [bump] using phdrs_byte_len ph lo hi
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d,e⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
  · simp [h.slot]

theorem Called.frame (h : Stack s x) (r : Called s src off ph x y) :
    Frame (keep s) x.ram y.ram := by
  have := h.high
  have f : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  rw [r.mem]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
    fun _ k lo hi => k ⟨by omega,by omega⟩

structure Tested (x y : View) : Prop where
  pc : y.pc = if x.regs[0] = 0 then 0x206036 else 0x206198
  regs : y.regs = x.regs
  mem : y.ram = x.ram

theorem test (pc : x.pc = 0x20602d) : Cert 2 x (Tested x) := by
  apply Cert.atPc pc
  reg_step ip20602d with [Form.test64]
  direct_jcc32 ip206030 to 0x206198 else 0x206036
  apply Cert.done
  refine ⟨?_,rfl,rfl⟩
  change (if (!(x.regs[0] &&& x.regs[0] == 0)) then _ else _) = _
  simp [BitVec.and_self]

end Kernel.Proofs.Direct.ProcRecovery.Table
