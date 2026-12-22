import Kernel.Proofs.FsSyscallOpenReturn
import Kernel.Proofs.FsSyscallPipe2Scans

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x : View}

theorem ns_sign (af : Bool) (v : Addr) : condHolds 9#4 (testSpec af v v) = !v.msb := by
  change (!(v &&& v).msb) = _
  rw [BitVec.and_self]

theorem allocTestA (pc : x.pc = 0x203dca) :
    OtherCert K 2 x (fun y => y.pc = (if x.regs[0].msb then 0x203eef else 0x203dd3) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203dca rfl unchanged rfl) with []
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203dcd rfl unchanged rfl) 0x203eef 0x203dd3
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  simp [StatusFlags.ofRFLAGS_store]
  rw [Pipe2.test_sign]

theorem retestA (pc : x.pc = 0x203ef2) :
    OtherCert K 3 x (fun y => y.pc = (if x.regs[0].msb then 0x203efe else 0x203e3c) ∧
      y.regs[2] = x.regs[12] ∧ KeepsRegs [2] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ Open.ip203ef2 rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ Open.ip203ef5 rfl unchanged rfl) with []
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ Open.ip203ef8 rfl unchanged rfl) 0x203e3c 0x203efe
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store]
    rw [ns_sign]
    cases x.regs[0].msb <;> simp
  · intro j hj keep
    simp at keep
    simp only [Vector.getElem_set,eq_false (show (2:Nat) ≠ j by omega),↓reduceIte]

theorem createdA (hK : ∀ q, K q → ¬ Area q) (pc : x.pc = 0x203dd3)
    (bp : x.regs[5] = 0x123ff10) :
    OtherCert K 6 x (fun y => y.pc = (if x.regs[0].msb then 0x203efe else 0x203e3c) ∧
      y.regs[2] = x.regs[12] ∧ y.regs[13] = 1 ∧ KeepsRegs [2,13] x.regs y.regs ∧
      y.ram = memStore x.ram 0x123fee4#64 (x.regs[0].setWidth 32)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203dd3 rfl unchanged rfl) with [bp]
  · exact stackInside (by decide) (by decide)
  · exact avoidStack hK _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ OpenGap.ip203dd6 rfl unchanged rfl) with [Direct.Form.imm32X]
  all_goals try exact trivial
  refine AvoidCert.jump (markOther _ _ OpenGap.ip203ddc rfl unchanged rfl) 0x203ef2
    (by decide +kernel) (by decide) rfl ?_
  slot_avoid_step (markOther _ _ Open.ip203ef2 rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ Open.ip203ef5 rfl unchanged rfl) with []
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ Open.ip203ef8 rfl unchanged rfl) 0x203e3c 0x203efe
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,by simp,?_,by simp⟩
  · simp [StatusFlags.ofRFLAGS_store]
    rw [ns_sign]
    cases x.regs[0].msb <;> simp
  · intro j hj keep
    simp at keep
    simp only [Vector.getElem_set,eq_false (show (2:Nat) ≠ j by omega),
      eq_false (show (13:Nat) ≠ j by omega),↓reduceIte]

theorem failedA (pc : x.pc = 0x203eef) :
    OtherCert K 4 x (fun y => y.pc = (if x.regs[0].msb then 0x203efe else 0x203e3c) ∧
      y.regs[2] = x.regs[12] ∧ y.regs[13] = 0 ∧ KeepsRegs [2,13] x.regs y.regs ∧
      y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ Open.ip203eef rfl unchanged rfl) with [Direct.PrepCert.Form.xor32X]
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ Open.ip203ef2 rfl unchanged rfl) with []
  all_goals try exact trivial
  slot_avoid_step (markOther _ _ Open.ip203ef5 rfl unchanged rfl) with []
  all_goals try exact trivial
  refine AvoidCert.jcc32 (markOther _ _ Open.ip203ef8 rfl unchanged rfl) 0x203e3c 0x203efe
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,by simp,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store]
    rw [ns_sign]
    cases x.regs[0].msb <;> simp
  · intro j hj keep
    simp at keep
    simp only [Vector.getElem_set,eq_false (show (2:Nat) ≠ j by omega),
      eq_false (show (13:Nat) ≠ j by omega),↓reduceIte]

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
