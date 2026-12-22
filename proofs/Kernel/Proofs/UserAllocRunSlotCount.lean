import Kernel.Proofs.UserAllocRunCount
import Kernel.Proofs.UserAllocRunMasks
import Kernel.Proofs.SlotModel

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

namespace UserAlloc

def decMem64 (rex : UInt8) (am : AddrMode) : Form :=
  { Direct.UserAlloc.decMem64 rex am with
    guard := fun x => Inside Workspace (x.ea am (3+am.tail.length)) 8 }

def addMem64 (rex : UInt8) (am : AddrMode) (v : BitVec 32) : Form :=
  { Direct.UserAlloc.addMem64 rex am v with
    guard := fun x => Inside Workspace (x.ea am (7+am.tail.length)) 8 }

theorem decMem64_local (rex am) : Local (decMem64 rex am) := by
  apply Direct.Form.local_of_mem
  intro x m h g
  have wd : Inside Workspace (x.ea am (3+am.tail.length)) 8 := g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 64) (wd.mono fun _ => Workspace.input)
  refine ⟨g,fun _ => ?_⟩
  simp only [decMem64,Direct.UserAlloc.decMem64]
  erw [rd]; rfl

theorem addMem64_local (rex am v) : Local (addMem64 rex am v) := by
  apply Direct.Form.local_of_mem
  intro x m h g
  have wd : Inside Workspace (x.ea am (7+am.tail.length)) 8 := g
  have rd := h.load (a := x.ea am (7+am.tail.length)) (n := 64) (wd.mono fun _ => Workspace.input)
  refine ⟨g,fun _ => ?_⟩
  simp only [addMem64,Direct.UserAlloc.addMem64]
  erw [rd]; rfl

end UserAlloc

slot_rule UserAlloc.decMem64_ok
slot_rule UserAlloc.addMem64_ok
slot_rule UserAlloc.ip2055e6
slot_rule UserAlloc.ip207b69
slot_rule UserAlloc.ip207a4b
slot_rule UserAlloc.and64Imm32_ok
slot_rule UserAlloc.andRaxImm32_ok
slot_rule UserAlloc.and32Imm8X_ok
slot_rule UserAlloc.shr32X_ok
slot_rule UserAlloc.ip20bac0
slot_rule UserAlloc.ip20bb20
slot_rule UserAlloc.ip205554
slot_rule UserAlloc.ip207b16

end Kernel.Proofs.Direct.SlotModel
