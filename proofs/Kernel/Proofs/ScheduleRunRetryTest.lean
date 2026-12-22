import Kernel.Proofs.ScheduleRunRetrySites
import Kernel.Proofs.RegistryPCJournal
import Kernel.Proofs.ScheduleRunCurrent

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {x y z : View} {v : Fin 16}

def switchRetry (m : Ram) (v : Fin 16) : Bool := (slotNum v == 0) && !(current m == 0)

theorem switchRetry.eq {m : Ram} :
    switchRetry m v = true ↔ v = 0 ∧ current m ≠ 0 := by
  have eq : (slotNum v == 0) = (v == 0) :=
    (by decide +kernel : ∀ t : Fin 16, (slotNum t == 0) = (t == 0)) v
  rw [switchRetry,eq]
  simp

structure RetryBits (v : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x208569
  al : y.regs[0].setWidth 8 = setccSpec (slotNum v == 0)
  hi : y.regs[15].setWidth 8 = setccSpec (!(current x.ram == 0))
  keep : KeepsRegs [0,15] x.regs y.regs
  ram : y.ram = x.ram

theorem retry_bits (pc : x.pc = 0x208558) (idx : x.regs[13] = slotNum v) :
    Registry.PC.Journal.Cert 4 x (RetryBits v x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip208558 rfl unchanged) with [idx]
  slot_avoid_step (mark _ _ ip20855b rfl unchanged) with
    [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite,StatusFlags.ofRFLAGS_store]
  slot_avoid_step (mark _ _ ip20855e rfl unchanged) with [Direct.ProcessRun.cmpDword]
  · exact currentSlot.mono fun _ hp => hp.input
  slot_avoid_step (mark _ _ ip208565 rfl unchanged) with
    [Direct.PrepCert.Form.setByteX,Direct.PrepParams.byteWrite,StatusFlags.ofRFLAGS_store,neq_branch]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp [Direct.PrepParams.low_byte]
    change setccSpec ((slotNum v &&& slotNum v) == 0) = _
    rw [BitVec.and_self]
    rfl
  · simp [Direct.PrepParams.low_byte]
    exact congrArg setccSpec (neq_branch (current x.ram) 0)
  intro j hj away
  simp at away
  simp [Ne.symm away.1,Ne.symm away.2]

theorem join_bits (af a b : Bool) :
    (andSpec af (setccSpec b) (setccSpec a)).1 = setccSpec (a && b) := by
  cases a <;> cases b <;> rfl

theorem branch_bit (a : Bool) :
    (if condHolds 5 (cmpSpec (setccSpec a) 1) then 0x20857e#64 else 0x208572) =
    (if a then 0x208572 else 0x20857e) := by cases a <;> decide

structure RetryChoice (flagBit : Bool) (x y : View) : Prop where
  pc : y.pc = if flagBit then 0x208572 else 0x20857e
  flag : y.regs[15].setWidth 8 = setccSpec flagBit
  keep : KeepsRegs [0,15] x.regs y.regs
  ram : y.ram = x.ram

theorem retry_choice (bits : RetryBits v x y) :
    Registry.PC.Journal.Cert 3 y (RetryChoice (switchRetry x.ram v) x) := by
  apply AvoidCert.atPc bits.pc
  slot_avoid_step (mark _ _ ip208569 rfl unchanged) with
    [Direct.PrepCert.Form.andBytesX,Direct.PrepParams.byteAlu,bits.al,bits.hi,join_bits]
  slot_avoid_step (mark _ _ ip20856c rfl unchanged) with
    [Direct.PrepCert.Form.cmpByteX,Direct.PrepParams.low_byte]
  refine AvoidCert.jcc (mark _ _ ip208570 rfl unchanged) 0x20857e 0x208572
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,?_,bits.ram⟩
  · simp only [StatusFlags.ofRFLAGS_store]
    exact branch_bit _
  · simp [Direct.PrepParams.low_byte,switchRetry]
  intro j hj away
  have old := bits.keep j hj away
  simp at away
  simp [Ne.symm away.2,old]

theorem retry_branch (pc : x.pc = 0x208558) (idx : x.regs[13] = slotNum v) :
    Registry.PC.Journal.Cert 7 x (RetryChoice (switchRetry x.ram v) x) :=
  Registry.PC.Journal.Cert.bind (retry_bits pc idx) fun _ bits => retry_choice bits

end Kernel.Proofs.Direct.SlotModel.Schedule
