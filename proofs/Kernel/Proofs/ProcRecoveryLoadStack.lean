import Kernel.Proofs.ProcRecoveryLoadBeginSites
import Kernel.Proofs.ProcRecoveryLoadEndSites
import Kernel.Proofs.ProcRecoveryLoadCaller

namespace Kernel.Proofs.Direct.ProcRecovery.Load
open X86 X86.Machine X86Proofs Kernel.Proofs.KernelObjects.ElfLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem pushes : UserCopy.SaveSites 0x2062b0 := by constructor <;> decide +kernel
theorem pops : UserCopy.PopSites 0x206512 := by constructor <;> decide +kernel

variable {i : Fin 16} {s src info : Addr} {x y z : View}

theorem Caller.below (h : Caller i s src info x) (k : Nat) (small : k ≤ 256) :
    (s-bump k).toNat = s.toNat-k := by
  have size : (bump k).toNat = k := addr_nat (by omega)
  have := h.low
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),size]

theorem Caller.stackArea (h : Caller i s src info x) (k len : Nat)
    (small : k ≤ 256) (fit : len ≤ k+16) : Inside Workspace (s-bump k) len := by
  have := h.below k small
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  exact ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem Caller.saved (h : Caller i s src info x) : Inside Workspace (s-40) 56 :=
  h.stackArea 40 56 (by decide) (by decide)

theorem Caller.header (h : Caller i s src info x) : Inside Inputs info 20 := by
  have := h.low
  have := h.stack
  have := h.dest
  have := h.high
  exact ⟨by omega,by omega,fun _ l u => .inl (.inr (.inl ⟨by omega,by omega⟩))⟩

theorem Caller.words (h : Caller i s src info x) :
    UserCopy.Words (s-40) 0x2016fd x (UserCopy.saved (s-40) x) :=
  UserCopy.saved_words h.saved (by rw [show s-40+48 = s+8 by bv_omega]; exact h.fetch)

theorem save (h : Caller i s src info x) : Cert 7 x (UserCopy.Pushed 0x2062b0 (s-40) x) :=
  UserCopy.saveAt pushes h.pc (by rw [h.sp]; bv_omega) h.saved

structure Exited (s : Addr) (x y z : View) : Prop where
  pc : z.pc = 0x2016fd
  sp : z.regs[4] = s+16
  ax : z.regs[0] = 0
  bx : z.regs[3] = x.regs[3]
  bp : z.regs[5] = x.regs[5]
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  r14 : z.regs[14] = x.regs[14]
  r15 : z.regs[15] = x.regs[15]
  mem : z.ram = y.ram

theorem release (pc : y.pc = 0x206506) (sp : y.regs[4] = s-112) :
    Cert 3 y (fun z => z.pc = 0x206512 ∧ z.regs[4] = s-40 ∧ z.regs[0] = 0 ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  direct_step ip206506
  direct_jump ip206508 to 0x20650e
  direct_step ip20650e
  apply Cert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp [sp,Form.add_value,BitVec.sub_eq_add_neg,BitVec.add_assoc]
  · simp [Form.xor_self]

theorem leave (h : Caller i s src info x) (pc : y.pc = 0x206506) (sp : y.regs[4] = s-112)
    (words : UserCopy.Words (s-40) 0x2016fd x y.ram) : Cert 10 y (Exited s x y) := by
  refine (release pc sp).bind (m := 7) ?_
  rintro z ⟨ip,top,zero,mem⟩
  have w : UserCopy.Words (s-40) 0x2016fd x z.ram := mem.symm ▸ words
  refine (UserCopy.restoreAt pops ip top h.saved (by decide) w).weaken fun _ r =>
    ⟨r.pc,?_,(r.regs 0 (by decide) (by decide)).trans zero,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,
      r.mem.trans mem⟩
  rw [r.sp]
  bv_omega

end Kernel.Proofs.Direct.ProcRecovery.Load
