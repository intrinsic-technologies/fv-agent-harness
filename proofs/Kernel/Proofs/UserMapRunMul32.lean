import Kernel.Proofs.RegisterExtra
import Kernel.Proofs.UserMapRunRegs
import Kernel.Proofs.UserMapRunLayout
import Kernel.Proofs.ProcRecoverySlots

namespace Kernel.Proofs.Direct.UserMap
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

def imul32Imm32 (m : UInt8) (v : BitVec 32) : Form :=
  Form.alu (0x69 :: m :: immBytes 32 v) (gprNumber 0 0 (modrmReg m)) 4 fun x q =>
    imulSpec (fun i => oracleBit (oracleSkip q i))
      ((x.reg (gprNumber 0 0 (modrmRm m))).setWidth 32) (v.signExtend 32)

theorem imul32Imm32_ok (m : UInt8) (v : BitVec 32)
    (hm : modrmMod m = 3) : Verified (imul32Imm32 m v) := by
  apply Form.aluInput_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.imul_r_r_imm32_step s h [] (by simp) (by simp)
    32 (.inr rfl) (legacyContext_operand_size s.DS) rfl rfl m hm v hc lo

theorem proc_slot32 : ∀ s : Fin 16,
    ((((Transport.proc KernelLinkMap.pinned s - 0x20d210#64) >>> 4).setWidth 32) *
      0xb823ee09#32).setWidth 64 = bump s.val := by
  intro s
  change (KernelObjects.Proc.slotOf (Transport.proc .pinned s)).setWidth 64 = _
  rw [ProcRecovery.slotOf_proc]
  apply BitVec.eq_of_toNat_eq
  simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

theorem ip2056c0 : Site 0x2056c0 (imul32Imm32 0xff 0xb823ee09) :=
  ⟨imul32Imm32_ok _ _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

theorem ip20541e : Site 0x20541e (imul32Imm32 0xc1 0xb823ee09) :=
  ⟨imul32Imm32_ok _ _ rfl, Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),
    by decide +kernel, by intro s t; rfl⟩

end Kernel.Proofs.Direct.UserMap
