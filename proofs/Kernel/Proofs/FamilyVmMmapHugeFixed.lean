import Kernel.Proofs.UserCopyRunSlotBulk

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86Proofs
set_option autoImplicit false

theorem ip20b98a : Site 0x20b98a (Direct.UserCopy.Leaf.addRax 0x48 0x200000) :=
  ⟨UserCopy.Leaf.addRax_ok _ _ (by unfold RexWPrefix; decide),
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc
