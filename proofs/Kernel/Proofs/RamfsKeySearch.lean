import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsNames
import Kernel.Proofs.Fill

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 460000

variable {x y : View}

theorem keySkip (pc : x.pc = 0x203920) (bp : x.regs[5] = 0x123ffd0)
    (dx : x.regs[2] = 1) (taken : memLoad x.ram 0x224b48 64 = 2) :
    GuardCert 14 x (fun y => y.pc = 0x203930 ∧ y.regs[3] = 2 ∧ y.regs[12] = 0x226bd8 ∧
      KeepsRegs [3,12,13,15] x.regs y.regs ∧ y.ram = memStore x.ram 0x123ffa0 1#64) := by
  have first : memLoad x.ram 0x224b48#64 64 = 2#64 := taken
  apply GuardCert.atPc pc
  journal_rf_key_entry [bp,dx]
  journal_rf_key_test [first]
  journal_rf_key_found [first]
  journal_rf_key_skip [pc]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)

theorem keySelect (pc : x.pc = 0x203930) (bx : x.regs[3] = 2)
    (vacant : memLoad x.ram 0x226bb0 64 = 0) :
    GuardCert 4 x (fun y => y.pc = 0x203943 ∧ y.regs[13] = 0x40d0 ∧ y.regs[15] = 0 ∧
      KeepsRegs [13,15] x.regs y.regs ∧ y.ram = x.ram) := by
  have free : memLoad x.ram 0x226bb0#64 64 = 0#64 := vacant
  apply GuardCert.atPc pc
  journal_rf_key_test [bx,free]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)

theorem keyCall (pc : x.pc = 0x203943) (sp : x.regs[4] = 0x123ff90)
    (off : x.regs[13] = 0x40d0) :
    GuardCert 5 x (fun y => Fill.Caller 0x123ff80 0x203959 0x226bb0 0x2068 y ∧
      y.regs[14] = 0x226bb0 ∧ Fill.value y = 0 ∧ KeepsRegs [2,4,6,7,14] x.regs y.regs ∧
      y.ram = memStore x.ram 0x123ff88 0x203959#64) := by
  apply GuardCert.atPc pc
  journal_rf_key_call [sp,off]
  apply GuardCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,?_,by decide,?_⟩,?_,?_,?_,?_⟩
  · simp [sp]
  · simp
  · simp [bump]
  · intro _
    direct_bounds
  · direct_bounds
  · intro _
    decide
  · simp [sp,word64_at]
  · simp
  · simp [Fill.value,Form.xor_self] <;> rfl
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [sp]

end Kernel.Proofs.Direct.Ramfs
