import Kernel.Proofs.RegisterExtra
import Kernel.Proofs.PrepMapRegs
import Kernel.Proofs.RandomRunLoad
import X86Proofs.Instructions.Not.Generated.R.Step

namespace Kernel.Proofs.Direct.UserCopy
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

irq_rule X86Proofs.not_r32_rex_step

def not32X (rex m : UInt8) : Form :=
  Form.assign [rex,0xf7,m] (rmReg rex m) fun x =>
    notSpec ((x.reg (rmReg rex m)).setWidth 32)

theorem not32X_ok (rex m : UInt8) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) (hu : modrmReg m = 2) : Verified (not32X rex m) := by
  apply Form.assign_ok (.inr rfl)
  intro _ s h hc lo
  exact IRQ.Library.X86Proofs.not_r32_rex_step s h rex m hr hm hu hc lo

def imul32X (rex m : UInt8) (v : BitVec 32) : Form :=
  Form.alu (rex :: 0x69 :: m :: immBytes 32 v) (srcReg rex m) 4 fun x q =>
    imulSpec (fun i => oracleBit (oracleSkip q i))
      ((x.reg (rmReg rex m)).setWidth 32) (v.signExtend 32)

theorem imul32X_ok (rex m : UInt8) (v : BitVec 32) (hr : RexNoWPrefix rex.toBitVec)
    (hm : modrmMod m = 3) : Verified (imul32X rex m v) := by
  apply Form.aluInput_ok (.inr rfl)
  intro _ s h hc lo
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr.rexPrefix
  have step := IRQ.Library.X86Proofs.imul_r_r_imm32_step s h [rex]
    (by simpa using hr.rexPrefix.scanPrefix) (by simp) 32 (.inr rfl)
    (by rw [sc]; exact hr.operand_size s.DS)
    (by rw [sc]; rfl) (by rw [sc]; rfl) m hm v hc lo
  simp only [sc] at step
  exact step

theorem ip205de4 : Site 0x205de4 (imul32X 0x44 0xef 0xb823ee09) :=
  ⟨imul32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem load9 (pc : Addr) (h : pc = 0x207d88 ∨ pc = 0x207e68) :
    Site pc (RandomRun.load32X 0x46 1 (.sib 7 (some 9) 0 .none)) := by
  refine ⟨RandomRun.load32X_ok _ _ _ (by unfold RexNoWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,RandomRun.load32X_local _ _ _,?_,by intro s t; rfl⟩
  rcases h with rfl | rfl <;> decide +kernel

theorem invert9 (pc : Addr) (h : pc = 0x207d8c ∨ pc = 0x207e6c) :
    Site pc (not32X 0x41 0xd1) := by
  refine ⟨not32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),?_,by intro s t; rfl⟩
  rcases h with rfl | rfl <;> decide +kernel

theorem test9 (pc : Addr) (h : pc = 0x207d8f ∨ pc = 0x207e6f) :
    Site pc (PrepMap.test32X 0x44 0xc9) := by
  refine ⟨PrepMap.test32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),?_,by intro s t; rfl⟩
  rcases h with rfl | rfl <;> decide +kernel

end Kernel.Proofs.Direct.UserCopy
