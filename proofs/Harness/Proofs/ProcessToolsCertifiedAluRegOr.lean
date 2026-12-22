import Harness.Proofs.ProcessToolsCertifiedAluRegAnd

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessTools.Certified
open Harness.Proofs.ProcessSlotTransport

private def aluRegOrRows : List LogicRow :=
  [.binary 0xc8 (fun _ => .or_r8_r8 0xc2 rfl (by decide) (by decide)),
   .binary 0x159 (fun _ => .or_r8_r8 0xc2 rfl (by decide) (by decide)),
   .binary 0x1f0 (fun _ => .or_al_imm8 0x80),
   .binary 0x746 (fun _ => .or_r32_r32_rex 0x44 0xfb (by decide) rfl),
   .binary 0xd74 (fun _ => .or_r8_imm8 0xc9 0xf0 rfl rfl (by decide)),
   .binary 0xdb6 (fun _ => .or_r32_r32 0xca rfl),
   .binary 0xde2 (fun _ => .or_r32_r32 0xca rfl),
   .binary 0xde4 (fun _ => .or_r8_imm8 0xca 0x80 rfl rfl (by decide)),
   .binary 0xdf0 (fun _ => .or_r32_imm32_rex 0x41 0xcd 0x80 (by decide) rfl rfl),
   .binary 0x12b9 (fun _ => .or_r8_imm8_rex 0x41 0xcb 0x30 (by decide) rfl rfl),
   .binary 0x1376 (fun _ => .or_r8_imm8_rex 0x41 0xcb 0x30 (by decide) rfl rfl),
   .binary 0x1474 (fun _ => .or_r8_imm8 0xcb 0x30 rfl rfl (by decide))]

def aluRegOr : List Nat := aluRegOrRows.map LogicRow.offset

theorem aluRegOr_cert (i : Nat) (h : i ∈ aluRegOr) : CertAt i := by
  have checked : aluRegOrRows.all LogicRow.check = true := by kernel_rfl
  exact LogicRow.cert checked h

end JobChannel.HTTPS.Agent.ProcessTools.Certified
