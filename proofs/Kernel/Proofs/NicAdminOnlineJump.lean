import Kernel.Proofs.NicExecGuard
import Kernel.Proofs.BranchJump

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem ip209411 : Site 0x209411 (Form.jmp32 0xfffffaba) :=
  ⟨Form.jmp32_ok _,Form.jmp32_local _,by decide +kernel,by intro s t; rfl⟩

theorem onlineJump {x : View} (pc : x.pc = 0x209411) :
    NicExec.GuardCert 1 x (fun y => y = {x with pc := 0x208ed0}) := by
  have jump : (0x209411 : Addr) + 5 + (0xfffffaba#32).signExtend 64 = 0x208ed0 := by
    decide +kernel
  refine .issue ip209411 pc ?_ (fun _ => .nil) fun _ => ?_
  · change (x.pc + 5 + (0xfffffaba#32).signExtend 64).toNat < 2^30
    rw [pc,jump]
    decide
  · change NicExec.GuardCert 0 {x with pc := x.pc + 5 + (0xfffffaba#32).signExtend 64} _
    rw [pc,jump]
    exact .done rfl

end Kernel.Proofs.Direct.NicAdmin
