import Kernel.Proofs.FsSyscallPipe2Scans
import Kernel.Proofs.AssemblyDriverCheckedAvoid
import Kernel.Proofs.ProcessRunKillScan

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

theorem slotTestA (pc : x.pc = 0x203cda) :
    OtherCert K 2 x (fun y => y.pc = (if x.regs[0].msb then 0x203efe else 0x203ce3) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ Open.ip203cda rfl unchanged rfl) with []
  refine AvoidCert.jcc32 (markOther _ _ Open.ip203cdd rfl unchanged rfl) 0x203efe 0x203ce3
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  simp [StatusFlags.ofRFLAGS_store]
  rw [Pipe2.test_sign]

theorem inoTestA (pc : x.pc = 0x203ce3) (bp : x.regs[5] = 0x123ff10) :
    OtherCert K 5 x (fun y =>
      y.pc = (if (memLoad x.ram 0x123fee4 32).setWidth 64 = 0xffffffff then 0x203d55 else 0x203cf3) ∧
      y.regs[2] = x.regs[0] ∧ y.regs[1] = (memLoad x.ram 0x123fee4 32).setWidth 64 ∧
      KeepsRegs [0,1,2] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ Open.ip203ce3 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ Open.ip203ce6 rfl unchanged rfl) with [bp]
  · slot_guard [bp]
  slot_avoid_step (markOther _ _ Open.ip203ce9 rfl unchanged rfl) with []
  slot_avoid_step (markOther _ _ Open.ip203cee rfl unchanged rfl) with []
  refine AvoidCert.jcc (markOther _ _ Open.ip203cf1 rfl unchanged rfl) 0x203d55 0x203cf3
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,by simp,?_,rfl⟩
  · simp [StatusFlags.ofRFLAGS_store,ProcessKill.cmpZ]
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c⟩ := keep
    simp [Ne.symm a,Ne.symm b,Ne.symm c]

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
