import Kernel.Proofs.FsSyscallOpenGapSites
import Kernel.Proofs.ProcessRunKillScan
import Kernel.Proofs.AssemblyDriverCheckedAvoid

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x : View}

def accMode (fl : Addr) : Addr := (fl.setWidth 32 &&& 3#32).setWidth 64

theorem modeA (pc : x.pc = 0x203cb8) :
    OtherCert K 5 x (fun y =>
      y.pc = (if (x.regs[3].setWidth 32 &&& 3#32) = 3#32 then 0x203efe else 0x203cd0) ∧
      y.regs[0] = 0xffffffffffffffea ∧ y.regs[12] = accMode x.regs[3] ∧
      KeepsRegs [0,12] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ OpenGap.ip203cb8 rfl unchanged rfl) with [Form.move32X]
  slot_avoid_step (markOther _ _ OpenGap.ip203cbb rfl unchanged rfl) with [Form.imm83,Form.immGroup,
    Form.ImmMode.code,Form.ImmMode.width,Form.ImmMode.word,Form.ImmMode.rm,UserMap.and_value]
  slot_avoid_step (markOther _ _ OpenGap.ip203cbf rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ OpenGap.ip203cc6 rfl unchanged rfl) with [Form.imm83,Form.immGroup,
    Form.ImmMode.code,Form.ImmMode.width,Form.ImmMode.word,Form.ImmMode.rm]
  refine AvoidCert.jcc32 (markOther _ _ OpenGap.ip203cca rfl unchanged rfl) 0x203efe 0x203cd0
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,ProcessKill.cmpZ]
  · simp
  · simp [accMode]
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
