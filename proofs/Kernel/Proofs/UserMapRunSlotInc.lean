import Kernel.Proofs.SlotModel
import Kernel.Proofs.UserMapRunInc

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

def UserMap.incMem64 (rex : UInt8) (am : AddrMode) : Form :=
  { Direct.UserMap.incMem64 rex am with
    guard := fun x => Inside Workspace (x.ea am (3+am.tail.length)) 8 }

slot_rule UserMap.incMem64_ok

theorem UserMap.incMem64_local (rex am) : Local (UserMap.incMem64 rex am) := by
  apply Direct.Form.local_of_mem
  intro x m h g
  have guard : Inside Workspace (x.ea am (3+am.tail.length)) 8 := g
  have rd := h.load (a := x.ea am (3+am.tail.length)) (n := 64)
    (guard.mono fun _ => Workspace.input)
  refine ⟨g,fun _ => ?_⟩
  simp only [UserMap.incMem64,Direct.UserMap.incMem64]
  erw [rd]; rfl

slot_rule UserMap.ip20548d

end Kernel.Proofs.Direct.SlotModel
