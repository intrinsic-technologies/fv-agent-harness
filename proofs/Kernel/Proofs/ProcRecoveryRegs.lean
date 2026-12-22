import Kernel.Proofs.DirectRegs
import X86Proofs.Instructions.Movzx.Generated.RR16.Step

namespace Kernel.Proofs.Direct.ProcRecovery
open X86 X86.Helpers X86.Machine X86Proofs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

irq_rule X86Proofs.movzx_r_r16_step

def movzx16 (m : UInt8) : Form :=
  Form.assign [0x0f,0xb7,m] (gprNumber 0 0 (modrmReg m)) fun x =>
    ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 16).setWidth 32

theorem movzx16_ok (m : UInt8) (hm : modrmMod m = 3) : Verified (movzx16 m) := by
  apply Form.assign_ok (.inr rfl)
  intro _ s h hc lo
  have step := IRQ.Library.X86Proofs.movzx_r_r16_step s h [] (by simp) (by decide)
    32 (.inr rfl) rfl rfl rfl m hm hc lo
  simp only [Operand.read_reg16] at step
  exact step

def movzx16X (rex m : UInt8) : Form :=
  Form.assign [rex,0x0f,0xb7,m] (srcReg rex m) fun x =>
    ((x.reg (rmReg rex m)).setWidth 16).setWidth 32

theorem movzx16X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (movzx16X rex m) := by
  apply Form.assign_ok (.inr rfl)
  intro _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.movzx_r_r16_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp)
    32 (.inr rfl) (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) m hm hc lo
  simp only [sc,Operand.read_reg16] at step
  exact step

theorem movzx16_local (m) : Local (movzx16 m) :=
  Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem movzx16X_local (rex m) : Local (movzx16X rex m) :=
  Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩)

theorem ip20601a : Site 0x20601a (movzx16 0xc9) :=
  ⟨movzx16_ok _ rfl,movzx16_local _,by decide +kernel,by intro s t; rfl⟩

theorem ip20605c : Site 0x20605c (movzx16X 0x41 0xf6) :=
  ⟨movzx16X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,movzx16X_local _ _,
    by decide +kernel,by intro s t; rfl⟩

end Kernel.Proofs.Direct.ProcRecovery
