import Kernel.Proofs.BorrowFormsResult
import Kernel.Proofs.PrepMapBytes
import Kernel.Proofs.PrepMemoryRegs

namespace Kernel.Proofs.Direct.Borrow
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem ip208c04 : Site 0x208c04 (PrepMemory.neg32 0xd8) :=
  ⟨PrepMemory.neg32_ok _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩), by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.Borrow
