import Kernel.Proofs.LoaderBoundaryLogRules
import Kernel.Proofs.SysTransitionTarget

namespace Kernel.Proofs.Direct.SlotModel.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (LogCert)
open SlotModel.SysTransition
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {x y z u : View}

theorem logActive (pc : x.pc = 0x200c70) (sp : x.regs[4] = 0x123ff48)
    (arg : x.regs[7] = stackTF) (cur : memLoad x.ram 0x20d1f0 32 = i.val.toUInt32.toBitVec) :
    LogCert Site 10 x (Active i x) := by
  have read : memLoad x.ram 0x20d1f0#64 32 = i.val.toUInt32.toBitVec := cur
  apply LogCert.atPc pc
  slot_log_step ip200c70 with [sp]
  · slot_guard []
  slot_log_step ip200c71 with []
  slot_log_step ip200c74 with []
  · slot_guard []
  slot_log_step ip200c76 with []
  · slot_guard []
  slot_log_step ip200c78 with []
  · slot_guard []
  slot_log_step ip200c79 with []
  · slot_guard []
  slot_log_step ip200c7a with [read]
  · exact currentSlot.mono fun _ h => h.input
  slot_log_step ip200c80 with []
  slot_log_step ip200c85 with []
  refine LogCert.jcc ip200c88 0x200cf9 0x200c8a (by decide +kernel) rfl (by decide) rfl ?_
  apply LogCert.done
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (if condHolds 4 (StatusFlags.ofRFLAGS
      ((cmpSpec (slotNum i) 0xffffffff).store x.flags)) then (0x200cf9 : Addr) else 0x200c8a) = _
    rw [StatusFlags.ofRFLAGS_store,slot_active]
    rfl
  · simp
  · simp [arg]
  · simp [slotNum]
  · simp [spill]

theorem logSaveArgs (a : Active i x y) : LogCert Site 6 y (SavingCall i x) := by
  apply LogCert.atPc a.pc
  slot_log_step ip200c8a with [a.tf]
  slot_log_step ip200c8d with [a.slot,slot_stride,Direct.Form.mulImm32,Direct.Form.mul_value]
  slot_log_step ip200c94 with []
  slot_log_step ip200c9b with []
  slot_log_step ip200c9e with []
  refine LogCert.call ip200ca1 0x2020b0 0x200ca6 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [a.sp]
  · rw [a.sp]
    exact .store (by decide) (by decide)
  apply LogCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [a.sp]
  · simp [proc_addr]
  · simp
  · simp
  · simp [proc_addr]
  · simp
  · simp [saveStack,a.sp,a.mem]

theorem logCallSave (pc : x.pc = 0x200c70) (sp : x.regs[4] = 0x123ff48)
    (arg : x.regs[7] = stackTF) (cur : memLoad x.ram 0x20d1f0 32 = i.val.toUInt32.toBitVec) :
    LogCert Site 16 x (SavingCall i x) :=
  (logActive pc sp arg cur).bind (k := 6) fun _ a => logSaveArgs a

theorem logCallTarget (h : SavingCall i y z) (c : Saved i z u) : LogCert Site 3 u (Target i u) := by
  have arg := (c.keep 14 (by decide) (by decide)).trans h.proc
  have bx := (c.keep 3 (by decide) (by decide)).trans h.bx
  have stride := (c.keep 15 (by decide) (by decide)).trans h.stride
  apply LogCert.atPc c.pc
  slot_log_step ip200ca6 with [arg]
  refine LogCert.call ip200ca9 0x200a20 0x200cae (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [c.sp]
  · rw [c.sp]
    exact .store (by decide) (by decide)
  refine LogCert.jump ip200a20 0x208280 (by decide +kernel) (by decide) rfl ?_
  apply LogCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp [c.sp]
  · simp
  · simp [bx]
  · simp [arg]
  · simp [stride]
  · simp [c.sp]

end Kernel.Proofs.Direct.SlotModel.LoaderBoundary
