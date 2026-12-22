import Kernel.Proofs.NicAdminSubmitPollSites
import Kernel.Proofs.EntryRestoreStringStart
import Kernel.Proofs.NicAdminBudget
import Kernel.Proofs.UserMapRunMasks

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x : View}

structure ClockStart (x y : View) : Prop where
  pc : y.pc = 0x209e31
  cx : y.regs[1] = 0x1601000
  tag : y.regs[2] = x.regs[13]
  time : y.regs[13] = x.regs[0]
  keep : KeepsRegs [0,1,2,13] x.regs y.regs
  ram : y.ram = x.ram

theorem startTimer (ip : x.pc = 0x209e1b) (nz : x.regs[14].setWidth 32 ≠ 0) :
    GuardCert 6 x (ClockStart x) := by
  apply GuardCert.atPc ip
  guard_step ip209e1b with []
  guard_step ip209e20 with []
  guard_step ip209e23 with []
  guard_step ip209e26 with []
  guard_step ip209e28 with [Form.test32X,PrepMap.test32X]
  refine Probe.near ip209e2b 0x209f18 0x209e31 (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,by simp,by simp,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq]
    exact ite_eq_right nz
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2.1,Ne.symm ne.2.2.2]

structure OwnerTest (x y : View) : Prop where
  path : (y.pc = 0x209e7d ∧ x.regs[0] ≠ 0) ∨ y.pc = 0x209e5c
  keep : KeepsRegs [0] x.regs y.regs
  ram : y.ram = x.ram

theorem testOwner (ip : x.pc = 0x209e55) (owner : x.regs[3] = 1) :
    GuardCert 3 x (OwnerTest x) := by
  apply GuardCert.atPc ip
  guard_step ip209e55 with [Form.imm83,Form.immGroup,Form.ImmMode.code,
    Form.ImmMode.width,Form.ImmMode.word,Form.ImmMode.rm,UserMap.and_value]
  guard_step ip209e58 with [Form.cmpReg32,PrepMap.cmpReg32]
  refine GuardCert.jcc ip209e5a 0x209e7d 0x209e5c (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,?_,rfl⟩
  · dsimp only
    split
    · rename_i cond
      refine .inl ⟨rfl,fun zero => ?_⟩
      simp [StatusFlags.ofRFLAGS_store,owner,zero] at cond
      exact (by decide : condHolds 4 (cmpSpec 1#32 0#32) ≠ true) cond
    · exact .inr rfl
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne]

def deadline (x : View) : Addr :=
  if x.regs[15].toNat ≤ (x.regs[0] - x.regs[13]).toNat then 0x209f16 else 0x209e74

structure DeadlineCheck (x y : View) : Prop where
  pc : y.pc = deadline x
  borrow : y.regs[1].setWidth 8 = Probe.borrow x.regs[14]
  left : y.regs[14] = (x.regs[14].setWidth 32 - 1#32).setWidth 64
  keep : KeepsRegs [0,1,14] x.regs y.regs
  ram : y.ram = x.ram

theorem DeadlineCheck.decreases {y : View} (h : DeadlineCheck x y)
    (again : y.regs[1].setWidth 8 = 0) : Probe.count y.regs[14] < Probe.count x.regs[14] := by
  rw [h.borrow] at again
  rw [h.left]
  exact Probe.count_decreases _ again

theorem deadlineCheck (ip : x.pc = 0x209e61) : GuardCert 5 x (DeadlineCheck x) := by
  apply GuardCert.atPc ip
  guard_step ip209e61 with [UserMap.sub64,Form.sub_value]
  guard_step ip209e64 with [Probe.budgetSub,Form.sub_value]
  guard_step ip209e68 with [PrepCert.Form.setByte,PrepParams.byteWrite]
  guard_step ip209e6b with [Form.cmp64]
  refine Probe.near ip209e6e 0x209f16 0x209e74 (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,?_,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,PrepParams.cmp_jae,decide_eq_true_eq,deadline] <;> rfl
  · simp [PrepParams.low_byte,Probe.borrow]
  · intro j hj ne
    simp at ne
    simp [Ne.symm ne.1,Ne.symm ne.2.1,Ne.symm ne.2.2]

theorem retryBranch (ip : x.pc = 0x209e74) :
    GuardCert 2 x (Probe.Branch (if x.regs[1].setWidth 8 = 0 then 0x209e50 else 0x209e78) x) := by
  apply GuardCert.atPc ip
  guard_step ip209e74 with [PrepCert.Form.testBytes]
  refine GuardCert.jcc ip209e76 0x209e50 0x209e78 (by decide) (by decide) (by decide) rfl ?_
  refine GuardCert.done ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq]
  rfl

theorem exhausted (ip : x.pc = 0x209e78) :
    GuardCert 1 x (Probe.Branch 0x209f16 x) := by
  apply GuardCert.atPc ip
  exact .issue ip209e78 rfl (by change (0x209f16 : Addr).toNat < 2^30; decide)
    (fun _ => .nil) fun _ => .done ⟨rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.NicAdmin.Submit

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
boundary_direction NicAdmin.Submit.startTimer
boundary_direction NicAdmin.Submit.testOwner
boundary_direction NicAdmin.Submit.deadlineCheck
boundary_direction NicAdmin.Submit.retryBranch
boundary_direction NicAdmin.Submit.exhausted
end Kernel.Proofs.Direct.LoaderBoundary.Direction
