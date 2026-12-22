import Kernel.Proofs.FamilyExecCommitVectorCall
import Kernel.Proofs.RoleLoaderTfSites

namespace Kernel.Proofs.Direct.SlotModel
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

slot_rule RoleLoader.ip20195e
slot_rule RoleLoader.ip201961
slot_rule RoleLoader.ip201968
slot_rule RoleLoader.ip20196c
slot_rule RoleLoader.ip2017a7
slot_rule RoleLoader.ip2017aa
slot_rule RoleLoader.ip2017ae
end Kernel.Proofs.Direct.SlotModel

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Direct.LoaderBoundary (AvoidCert)
open Direct.RoleLoader (StackRegs)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

theorem execVectorBack {i : Fin 16} {x : View} (pc : x.pc = 0x20195e)
    (ok : x.regs[0] = 0) (regs : StackRegs i 0x123fe40 x)
    (info : memLoad x.ram 0x123fe58 64 = 0x123fea8) :
    PhysicalJournal.Cert 7 x (fun y => y.pc = 0x2017b4 ∧ StackRegs i 0x123fe40 y ∧
      y.regs[15] = 0x123fea8 ∧ y.ram = x.ram) := by
  have addr : x.regs[5]+0xffffffffffffffc8#64 = 0x123fe58#64 := by rw [regs.bp]; decide
  have saved : memLoad x.ram 0x123fe58#64 64 = 0x123fea8#64 := info
  have eqZero (af : Bool) : condHolds 4#4 (testSpec af 0#64 0#64) = true := rfl
  have neZero (af : Bool) : condHolds 5#4 (testSpec af 0#64 0#64) = false := rfl
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip20195e rfl unchanged rfl) with [ok]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201961 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip201968 rfl unchanged rfl)
    with [ok,StatusFlags.ofRFLAGS_store,eqZero]
  refine AvoidCert.jump (markOther _ _ SlotModel.RoleLoader.ip20196c rfl unchanged rfl)
    0x2017a7 (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017a7 rfl unchanged rfl) with [ok,eqZero]
  slot_avoid_step (markOther _ _ SlotModel.RoleLoader.ip2017aa rfl unchanged rfl) with [addr,saved]
  · slot_guard [addr]
  refine AvoidCert.jcc32 (markOther _ _ SlotModel.RoleLoader.ip2017ae rfl unchanged rfl)
    0x20186f 0x2017b4 (by decide +kernel) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store]
  apply AvoidCert.done
  exact ⟨by simp [neZero],⟨by simpa using regs.sp,by simpa using regs.bp,by simpa using regs.bx⟩,
    by simp,rfl⟩

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
