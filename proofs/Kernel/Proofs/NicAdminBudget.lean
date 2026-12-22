import Kernel.Proofs.NicAdminRetrySites
import Kernel.Proofs.NicAdminPollTest

namespace Kernel.Proofs.Direct.NicAdmin.Probe
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View}

def count (v : Addr) := (v.setWidth 32).toNat

def borrow (v : Addr) := setccSpec (condHolds 2 (subSpec (v.setWidth 32) 1).2)

theorem count_decreases (v : Addr) (again : borrow v = 0) :
    count (((v.setWidth 32 - 1#32).setWidth 64)) < count v := by
  have pos : 1 ≤ (v.setWidth 32).toNat := by
    change (if decide ((v.setWidth 32).toNat < 1) then 1 else 0 : BitVec 8) = 0 at again
    by_cases h : (v.setWidth 32).toNat < 1
    · rw [decide_eq_true h] at again
      contradiction
    · omega
  unfold count
  have lim := (v.setWidth 32).isLt
  rw [BitVec.toNat_setWidth,BitVec.toNat_setWidth,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

structure Budget (stop check : Addr) (counter mark : Fin 32) (x y : View) : Prop where
  path : y.pc = stop ∨ y.pc = check
  byte : y.regs[mark.val].setWidth 8 = borrow x.regs[counter.val]
  left : y.regs[counter.val] = (x.regs[counter.val].setWidth 32 - 1#32).setWidth 64
  regs : KeepsRegs [0,1,2,counter.val] x.regs y.regs
  ram : y.ram = x.ram

theorem caps_budget (ip : x.pc = 0x208d23) :
    GuardCert 5 x (Budget 0x208ed0 0x208d39 12 1 x) := by
  apply GuardCert.atPc ip
  guard_step ip208d23 with [UserMap.sub64,Form.sub_value]
  guard_step ip208d26 with [budgetSub,Form.sub_value]
  guard_step ip208d2a with [PrepCert.Form.setByte,PrepParams.byteWrite]
  guard_step ip208d2d with [IngressFilter.cmpRax]
  refine near ip208d33 0x208ed0 0x208d39 (by decide) (by decide) (by decide) rfl ?_
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · dsimp only
    split <;> simp
  · simp [show (12 : Fin 32).val = 12 by rfl,
      PrepParams.low_byte,borrow]
  · simp [show (12 : Fin 32).val = 12 by rfl]
  · intro j hj ne
    change j ∉ [0,1,2,12] at ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.2]

theorem status_budget (ip : x.pc = 0x209cb2) :
    GuardCert 6 x (fun y => Budget 0x209cea 0x209cc9 14 2 x y ∧ y.regs[1] = 0xffffffff) := by
  apply GuardCert.atPc ip
  guard_step ip209cb2 with [UserMap.sub64,Form.sub_value]
  guard_step ip209cb5 with [budgetSub,Form.sub_value]
  guard_step ip209cb9 with [PrepCert.Form.setByte,PrepParams.byteWrite]
  guard_step ip209cbc with [Form.imm32]
  guard_step ip209cc1 with [IngressFilter.cmpRax]
  refine GuardCert.jcc ip209cc7 0x209cea 0x209cc9 (by decide) (by decide) (by decide) rfl ?_
  apply GuardCert.done
  refine ⟨⟨?_,?_,?_,?_,rfl⟩,by simp⟩
  · dsimp only
    split <;> simp
  · simp [show (14 : Fin 32).val = 14 by rfl,
      PrepParams.low_byte,borrow]
  · simp [show (14 : Fin 32).val = 14 by rfl]
  · intro j hj ne
    change j ∉ [0,1,2,14] at ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.1,Ne.symm ne.2.2.2]

theorem caps_again (ip : x.pc = 0x208d39) :
    GuardCert 2 x (Branch (if x.regs[1].setWidth 8 = 0 then 0x208d10 else 0x208d3d) x) := by
  apply GuardCert.atPc ip
  guard_step ip208d39 with [PrepCert.Form.testBytes]
  refine GuardCert.jcc ip208d3b 0x208d10 0x208d3d (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq]
  rfl

theorem status_again (ip : x.pc = 0x209cc9) :
    GuardCert 2 x (Branch (if x.regs[2].setWidth 8 = 0 then 0x209ca0 else 0x209ccd) x) := by
  apply GuardCert.atPc ip
  guard_step ip209cc9 with [PrepCert.Form.testBytes]
  refine GuardCert.jcc ip209ccb 0x209ca0 0x209ccd (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq]
  rfl

theorem caps_exhausted (ip : x.pc = 0x208d3d) :
    GuardCert 1 x (Branch 0x208ed0 x) := by
  apply GuardCert.atPc ip
  exact .issue ip208d3d rfl (by change (0x208ed0 : Addr).toNat < 2^30; decide) (fun _ => .nil) fun _ => .done ⟨rfl,rfl,rfl⟩

theorem status_exhausted (ip : x.pc = 0x209ccd) :
    GuardCert 1 x (Branch 0x209cea x) := by
  apply GuardCert.atPc ip
  exact .issue ip209ccd rfl (by change (0x209cea : Addr).toNat < 2^30; decide) (fun _ => .nil) fun _ => .done ⟨rfl,rfl,rfl⟩

theorem caps_value (ip : x.pc = 0x208d5b) (v : x.regs[0].setWidth 32 = 0x3028) :
    GuardCert 2 x (Branch 0x208d66 x) := by
  apply GuardCert.atPc ip
  guard_step ip208d5b with [PrepPci.cmpEax]
  refine near ip208d60 0x208ed0 0x208d66 (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,rfl,rfl⟩
  simp [StatusFlags.ofRFLAGS_store,v] <;> decide

end Kernel.Proofs.Direct.NicAdmin.Probe
