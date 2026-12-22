import Kernel.Proofs.RunGuardAnswerInvalid

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Direct
open Direct.LoaderBoundary (AvoidCert Avoids)
open Direct.Schedule (stackTF)
open Direct.SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
set_option pp.structureInstances false

variable {i : Fin 16} {x y : View} {ret : Addr}

theorem Checked.SlotModel.SysTransition.bad_active
    (pc : x.pc = 0x2071c8) (sp : x.regs[4] = 0x123ff50)
    (cur : memLoad x.ram 0x20d1f0 32 = i.val.toUInt32.toBitVec) :
    Journal.Cert 10 x (BadActive i x) := by
  have read : memLoad x.ram 0x20d1f0#64 32 = i.val.toUInt32.toBitVec := cur
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ ip2071c8 rfl Mx.unchanged) with [sp]
  refine AvoidCert.call (Mx.mark _ _ ip2071cb rfl Mx.unchanged)
    0x200d90 0x2071d0 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · apply above <;> simp [sp]
  slot_avoid_step (Mx.mark _ _ ip200d90 rfl Mx.unchanged) with [sp]
  · slot_guard []
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ ip200d91 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ ip200d94 rfl Mx.unchanged) with []
  · slot_guard []
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ ip200d95 rfl Mx.unchanged) with []
  · slot_guard []
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ ip200d96 rfl Mx.unchanged) with [read]
  · exact Direct.SlotModel.currentSlot.mono fun _ h => h.input
  slot_avoid_step (Mx.mark _ _ ip200d9c rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ ip200da1 rfl Mx.unchanged) with []
  refine AvoidCert.jcc (Mx.mark _ _ ip200da4 rfl Mx.unchanged)
    0x200dcf 0x200da6 (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (if condHolds 4 (StatusFlags.ofRFLAGS
      ((cmpSpec (slotNum i) 0xffffffff).store x.flags)) then (0x200dcf : Addr) else 0x200da6) = _
    rw [StatusFlags.ofRFLAGS_store,slot_active]
    rfl
  · simp
  · simp [stackTF]
  · simp [slotNum]
  · simp [badSpill]

theorem Checked.SlotModel.SysTransition.BadActive.call
    (a : BadActive i x y) : Journal.Cert 5 y (BadCall i x) := by
  apply AvoidCert.atPc a.pc
  slot_avoid_step (Mx.mark _ _ ip200da6 rfl Mx.unchanged) with [a.tf]
  slot_avoid_step (Mx.mark _ _ ip200da9 rfl Mx.unchanged) with [a.slot,slot_stride,Direct.Form.mulImm32,Direct.Form.mul_value]
  slot_avoid_step (Mx.mark _ _ ip200db0 rfl Mx.unchanged) with [proc_addr]
  slot_avoid_step (Mx.mark _ _ ip200db7 rfl Mx.unchanged) with []
  refine AvoidCert.call (Mx.mark _ _ ip200dbc rfl Mx.unchanged)
    0x200f70 0x200dc1 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [a.sp]
  · apply above <;> simp [a.sp]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [a.sp]
  · simp
  · simp
  · simp
  · simp [badStack,a.sp,a.mem]

registry_journal SlotModel.SysTransition.bad_sysret

theorem badSelection (a : FastSelection i ret x)
    (cur : ramReadU32 x.ram KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32)
    (bad : ¬ CanResume i x.ram) :
    Journal.Cert (badExitCost i x.ram) x (AtBadExit i ret x) := by
  have restore := Checked.SlotModel.SysTransition.FastSelection.restore a
  refine restore.bind (m := 5 + failedChecks i x.ram + 15) fun y h => ?_
  have now := (same_current (restoredGuards h)).trans cur
  have zero : y.regs[0] = 0 := by rw [h.mode,a.mode]; rfl
  rw [← restoredChecks h]
  have path := Checked.SlotModel.SysTransition.bad_sysret h a.jump zero
    (fun good => bad ((restored_valid h).mp good)) now
  exact path.weaken fun _ ⟨z,frame,call⟩ => ⟨y,z,h,frame,call⟩

end Kernel.Proofs.Registry.PC.Journal
