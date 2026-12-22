import Kernel.Proofs.FsSyscallPipe2Sites
import Kernel.Proofs.FsSyscallSeekKind
import Kernel.Proofs.UserCopyRunStack

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.SlotModel.SysSeek.Body (avoid_high)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

abbrev ACert := Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll

variable {x y : View}

def flagsOk (x : View) : Prop := (x.regs[2] &&& 0xfffffffffff7ffff == 0) = true

theorem flagsBad (pc : x.pc = 0x202cc0) (sp : x.regs[4] = 0x123ff18)
    (top : memLoad x.ram 0x123ff18 64 = 0x200cae) (bad : ¬ flagsOk x) :
    ACert 4 x (fun y => y.pc = 0x200cae ∧ y.regs[4] = 0x123ff20 ∧
      y.regs[0] = 0xffffffffffffffea ∧ KeepsRegs [0,4] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202cc0 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202cc7 rfl unchanged) with [Direct.Form.testF7]
  refine AvoidCert.jcc (mark _ _ ip202cce rfl unchanged) 0x202cd1 0x202cd0
    (by decide) (by decide) (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_zero]
  refine AvoidCert.retTo (mark _ _ ip202cd0 rfl unchanged) 0x200cae (by decide) ?_ ?_ ?_ ?_
  · exact ite_eq_right bad
  all_goals try direct_normalize
  · slot_guard [sp]
  · simpa [sp] using top
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp,?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2]

theorem flagsGood (pc : x.pc = 0x202cc0) (good : flagsOk x) :
    ACert 3 x (fun y => y.pc = 0x202cd1 ∧ y.regs[0] = 0xffffffffffffffea ∧
      KeepsRegs [0] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202cc0 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip202cc7 rfl unchanged) with [Direct.Form.testF7]
  refine AvoidCert.jcc (mark _ _ ip202cce rfl unchanged) 0x202cd1 0x202cd0
    (by decide) (by decide) (by decide) rfl (.done ?_)
  refine ⟨?_,by simp,?_,rfl⟩
  · simp only [StatusFlags.ofRFLAGS_store,Direct.Form.test_zero]
    exact ite_eq_left good
  intro j hj keep
  have ne : 0 ≠ j := fun e => keep (by simp [e])
  simp [ne]

theorem save (pc : x.pc = 0x202cd1) (sp : x.regs[4] = 0x123ff18) :
    ACert 7 x (Direct.UserCopy.Pushed 0x202cd1 0x123fee8 x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip202cd1 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ ip202cd2 rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip202cd5 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ ip202cd7 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ ip202cd9 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ ip202cdb rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact avoid_high (by decide) (by decide) (by decide)
  slot_avoid_step (mark _ _ ip202cdd rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact avoid_high (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,?_,rfl,?_⟩
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2]
  · simp [Direct.UserCopy.saved]

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
