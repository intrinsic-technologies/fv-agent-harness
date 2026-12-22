import Kernel.Proofs.SysTransitionCallSites
import Kernel.Proofs.ScheduleRunRestore
import Kernel.Proofs.ScheduleRunSlotSave

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {x y : View} {i : Fin 16}

def spill (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore x.ram
    0x123ff40 x.regs[5]) 0x123ff38 x.regs[15]) 0x123ff30 x.regs[14])
    0x123ff28 x.regs[3]) 0x123ff20 x.regs[0]

def saveStack (x : View) := memStore (spill x) 0x123ff18 0x200ca6#64

def slotNum (i : Fin 16) : Addr := i.val.toUInt32.toBitVec.setWidth 64

theorem slot_active (i : Fin 16) : condHolds 4 (cmpSpec (slotNum i) 0xffffffff) = false :=
  (by decide +kernel : ∀ j : Fin 16, condHolds 4 (cmpSpec (slotNum j) 0xffffffff) = false) i

theorem slot_stride (i : Fin 16) : slotNum i * 0x390#64 = Schedule.stride i :=
  (by decide +kernel : ∀ j : Fin 16, slotNum j * 0x390 = Schedule.stride j) i

theorem proc_addr (i : Fin 16) : Schedule.stride i + 0x20d210#64 = procAddr i :=
  (by decide +kernel : ∀ j : Fin 16, Schedule.stride j + 0x20d210 = procAddr j) i

theorem saveStack_frame (x : View) :
    Frame (fun p => ¬Window 0x123ff18 48 p) x.ram (saveStack x) := by
  direct_frame [saveStack,spill]

structure Active (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x200c8a
  sp : y.regs[4] = 0x123ff20
  tf : y.regs[7] = stackTF
  slot : y.regs[0] = slotNum i
  mem : y.ram = spill x

theorem check_active (pc : x.pc = 0x200c70) (sp : x.regs[4] = 0x123ff48)
    (arg : x.regs[7] = stackTF) (cur : memLoad x.ram 0x20d1f0 32 = i.val.toUInt32.toBitVec) :
    Cert 10 x (Active i x) := by
  have read : memLoad x.ram 0x20d1f0#64 32 = i.val.toUInt32.toBitVec := cur
  apply Cert.atPc pc
  slot_step ip200c70 with [sp]
  · slot_guard []
  slot_step ip200c71 with []
  slot_step ip200c74 with []
  · slot_guard []
  slot_step ip200c76 with []
  · slot_guard []
  slot_step ip200c78 with []
  · slot_guard []
  slot_step ip200c79 with []
  · slot_guard []
  slot_step ip200c7a with [read]
  · exact currentSlot.mono fun _ h => h.input
  slot_step ip200c80 with []
  slot_step ip200c85 with []
  refine Cert.jcc ip200c88 0x200cf9 0x200c8a (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (if condHolds 4 (StatusFlags.ofRFLAGS
      ((cmpSpec (slotNum i) 0xffffffff).store x.flags)) then (0x200cf9 : Addr) else 0x200c8a) = _
    rw [StatusFlags.ofRFLAGS_store,slot_active]
    rfl
  · simp
  · simp [arg]
  · simp [slotNum]
  · simp [spill]

structure SavingCall (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x2020b0
  sp : y.regs[4] = 0x123ff18
  dst : y.regs[7] = procAddr i
  src : y.regs[6] = stackTF
  bx : y.regs[3] = stackTF
  proc : y.regs[14] = procAddr i
  stride : y.regs[15] = Schedule.stride i
  mem : y.ram = saveStack x

theorem active_save (a : Active i x y) : Cert 6 y (SavingCall i x) := by
  apply Cert.atPc a.pc
  slot_step ip200c8a with [a.tf]
  slot_step ip200c8d with [a.slot,slot_stride]
  slot_step ip200c94 with []
  slot_step ip200c9b with []
  slot_step ip200c9e with []
  refine Cert.call ip200ca1 0x2020b0 0x200ca6 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [a.sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [a.sp]
  · simp [proc_addr]
  · simp
  · simp
  · simp [proc_addr]
  · simp
  · simp [saveStack,a.sp,a.mem]

theorem call_save (pc : x.pc = 0x200c70) (sp : x.regs[4] = 0x123ff48)
    (arg : x.regs[7] = stackTF) (cur : memLoad x.ram 0x20d1f0 32 = i.val.toUInt32.toBitVec) :
    Cert 16 x (SavingCall i x) :=
  (check_active pc sp arg cur).bind (m := 6) fun _ a => active_save a

theorem SavingCall.save (h : SavingCall i x y) : Cert 116 y (Saved i y) := by
  apply Schedule.proc_save_tf h.pc h.sp h.src h.dst
  rw [h.mem]
  exact word64_at _ _ _

end Kernel.Proofs.Direct.SlotModel.SysTransition
