import Kernel.Proofs.RamfsJournalSites
import Kernel.Proofs.RamfsKeyCounter
import Kernel.Proofs.RamfsKeyNode

namespace Kernel.Proofs.Direct.Ramfs
open NicExec (GuardCert)
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 460000

variable {x : View}

theorem keyWrite (pc : x.pc = 0x203959) (bp : x.regs[5] = 0x123ffd0)
    (off : x.regs[13] = 0x40d0) (addr : x.regs[14] = 0x226bb0)
    (parent : memLoad x.ram 0x123ffa0 64 = 1) (num : memLoad x.ram 0x4292e0 64 = 3) :
    GuardCert 9 x (fun y => y.pc = 0x203990 ∧ y.regs[0] = 0 ∧
      KeepsRegs [0,2] x.regs y.regs ∧ y.ram = keyStores x.ram) := by
  have rd : memLoad x.ram 0x123ffa0#64 64 = 1#64 := parent
  have id : memLoad x.ram 0x4292e0#64 64 = 3#64 := num
  apply GuardCert.atPc pc
  journal_rf_key_number [bp,addr,rd,id]
  journal_rf_key_fields [off,addr,id]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_⟩
  · simp [Form.xor_self]
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [keyStores]

theorem keyFinish (pc : x.pc = 0x2039a4) (bx : x.regs[3] = 2)
    (off : x.regs[13] = 0x40d0) (free : x.regs[15] = 0) :
    GuardCert 4 x (fun y => y.pc = 0x2039d4 ∧ y.regs[0] = 2 ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = memStore x.ram 0x226be1 0#8) := by
  apply GuardCert.atPc pc
  journal_rf_key_finish [off]
  journal_rf_key_found [free,bx]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)

private theorem keySign (af : Bool) : condHolds 8#4 (testSpec af 2#64 2#64) = false := rfl

theorem keyGuard (pc : x.pc = 0x2039d4) (ax : x.regs[0] = 2) :
    GuardCert 4 x (fun y => y.pc = 0x2039e7 ∧ y.regs[6] = 2 ∧
      KeepsRegs [0,6] x.regs y.regs ∧ y.ram = x.ram) := by
  apply GuardCert.atPc pc
  journal_direct_step ip2039d4 with []
  journal_reg_step ip2039d7 with [ax]
  journal_direct_jcc32 ip2039da to 0x203b50 else 0x2039e0
  journal_reg_step ip2039e0 with [keySign]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro j hj keep
    simp at keep
    simp (disch := omega)

theorem keyCounter (pc : x.pc = 0x2039e7) (num : memLoad x.ram 0x4292e0 64 = 4) :
    GuardCert 2 x (fun y => y.pc = 0x2039f5 ∧ y.regs = x.regs ∧ y.ram = x.ram) :=
  counterNotEqual (dest := 0x203acc) ip2039e7 ip2039ef pc (by decide +kernel) (by decide)
    (by decide +kernel) (by decide) (by decide) (by direct_bounds) num (by decide +kernel)

end Kernel.Proofs.Direct.Ramfs
