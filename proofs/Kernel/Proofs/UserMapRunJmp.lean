import Kernel.Proofs.BranchJump

namespace Kernel.Proofs.Direct.UserMap
set_option autoImplicit false
set_option maxRecDepth 8192

theorem ip20569f : Site 0x20569f (Form.jmp32 0x1e48) :=
  ⟨Form.jmp32_ok _,Form.jmp32_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip2056c7 : Site 0x2056c7 (Form.jmp32 0x24c4) :=
  ⟨Form.jmp32_ok _,Form.jmp32_local _,by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.UserMap
