import Kernel.Proofs.PrepQuietNearForm
import Kernel.Proofs.Fill

namespace Kernel.Proofs.Direct.PrepQuiet.Pins
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem ip20ae4e : Encoded 0x20ae4e (Form.imm32 0xbf 0x800000).bytes := by decide +kernel
theorem ip20ae53 : Encoded 0x20ae53 (Form.imm32 0xba 0x4000).bytes := by decide +kernel
theorem ip20ae58 : Encoded 0x20ae58 (Form.xor32 0xf6).bytes := by decide +kernel
theorem ip20ae5a : Encoded 0x20ae5a (Form.call 0xffffc091).bytes := by decide +kernel
theorem ip20aad1 : Encoded 0x20aad1 (Form.signed32 0x48 0xc0 0xffffffff).bytes := by decide +kernel
theorem ip20aad8 : Encoded 0x20aad8 (Form.addImm32 0x48 0xc4 0xd8).bytes := by decide +kernel
theorem ip20aadf : Encoded 0x20aadf (Form.pop 0x5b).bytes := by decide +kernel
theorem ip20aae0 : Encoded 0x20aae0 (Form.popX 0x41 0x5c).bytes := by decide +kernel
theorem ip20aae2 : Encoded 0x20aae2 (Form.popX 0x41 0x5d).bytes := by decide +kernel
theorem ip20aae4 : Encoded 0x20aae4 (Form.popX 0x41 0x5e).bytes := by decide +kernel
theorem ip20aae6 : Encoded 0x20aae6 (Form.popX 0x41 0x5f).bytes := by decide +kernel
theorem ip20aae8 : Encoded 0x20aae8 (Form.pop 0x5d).bytes := by decide +kernel
theorem ip20aae9 : Encoded 0x20aae9 Form.ret.bytes := by decide +kernel
theorem ip20034b : Encoded 0x20034b (Form.compare8 0x48 0xf8 0xff).bytes := by decide +kernel

end Kernel.Proofs.Direct.PrepQuiet.Pins
