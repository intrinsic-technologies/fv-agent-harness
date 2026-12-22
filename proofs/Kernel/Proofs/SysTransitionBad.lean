import Kernel.Proofs.SysTransitionBadSites
import Kernel.Proofs.SysTransitionValidate
import Kernel.Proofs.SysTransitionCall
import Kernel.Proofs.SysTransitionRequest
import Kernel.Proofs.ProcessRunExitStack

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.Schedule (AtFrame)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {x y z : View} {m : Ram}

def badSpill (x : View) : Ram :=
  memStore (memStore (memStore (memStore x.ram 0x123ff48 0x2071d0#64)
    0x123ff40 x.regs[5]) 0x123ff38 x.regs[3]) 0x123ff30 x.regs[0]

def badStack (x : View) : Ram :=
  memStore (badSpill x) 0x123ff28 0x200dc1#64

structure BadActive (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x200da6
  sp : y.regs[4] = 0x123ff30
  tf : y.regs[7] = stackTF
  slot : y.regs[0] = slotNum i
  mem : y.ram = badSpill x

structure BadCall (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x200f70
  sp : y.regs[4] = 0x123ff28
  proc : y.regs[7] = procAddr i
  status : y.regs[6] = 11
  bx : y.regs[3] = stackTF
  mem : y.ram = badStack x

theorem bad_active (pc : x.pc = 0x2071c8) (sp : x.regs[4] = 0x123ff50)
    (cur : memLoad x.ram 0x20d1f0 32 = i.val.toUInt32.toBitVec) :
    Cert 10 x (BadActive i x) := by
  have read : memLoad x.ram 0x20d1f0#64 32 = i.val.toUInt32.toBitVec := cur
  apply Cert.atPc pc
  slot_step ip2071c8 with [sp]
  refine Cert.call ip2071cb 0x200d90 0x2071d0 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  slot_step ip200d90 with [sp]
  · slot_guard []
  slot_step ip200d91 with []
  slot_step ip200d94 with []
  · slot_guard []
  slot_step ip200d95 with []
  · slot_guard []
  slot_step ip200d96 with [read]
  · exact currentSlot.mono fun _ h => h.input
  slot_step ip200d9c with []
  slot_step ip200da1 with []
  refine Cert.jcc ip200da4 0x200dcf 0x200da6 (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,?_,?_,?_,?_⟩
  · change (if condHolds 4 (StatusFlags.ofRFLAGS
      ((cmpSpec (slotNum i) 0xffffffff).store x.flags)) then (0x200dcf : Addr) else 0x200da6) = _
    rw [StatusFlags.ofRFLAGS_store,slot_active]
    rfl
  · simp
  · simp [stackTF]
  · simp [slotNum]
  · simp [badSpill]

theorem BadActive.call (a : BadActive i x y) : Cert 5 y (BadCall i x) := by
  apply Cert.atPc a.pc
  slot_step ip200da6 with [a.tf]
  slot_step ip200da9 with [a.slot,slot_stride]
  slot_step ip200db0 with []
  slot_step ip200db7 with []
  refine Cert.call ip200dbc 0x200f70 0x200dc1 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [a.sp]
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · simp [a.sp]
  · simp [proc_addr]
  · simp
  · simp
  · simp [badStack,a.sp,a.mem]

theorem trap_bad_return (h : AtFrame m 0x2071c8 x)
    (cur : ramReadU32 m KernelLinkMap.pinned.currentSlotAddr = i.val.toUInt32) :
    Cert 15 x (BadCall i x) :=
  (bad_active (i := i) h.pc h.sp (by rw [h.ram,current_load,cur])).bind
    (m := 5) fun _ a => a.call

theorem BadCall.frame (h : BadCall i x y) :
    Frame (fun p => ¬Window 0x123ff28 40 p) x.ram y.ram := by
  rw [h.mem]
  direct_frame [badStack,badSpill]

theorem BadCall.ret (h : BadCall i x y) : WordAt y.ram 0x123ff28 0x200dc1 := by
  rw [h.mem]
  exact WordAt.write _ _ _

theorem BadCall.outer (h : BadCall i x y) : WordAt y.ram 0x123ff48 0x2071d0 := by
  rw [h.mem]
  unfold badStack badSpill
  iterate 4 refine WordAt.past ?_ _ _ (by decide)
  exact WordAt.write _ _ _

theorem BadCall.push (h : BadCall i x y) :
    Cert 6 y (ProcessRun.ExitPushed y 0x123ff00 0x200dc1) :=
  ProcessRun.exit_push h.pc h.sp ⟨by decide,by decide⟩ h.ret.read

structure Reschedule (y : View) : Prop where
  pc : y.pc = 0x201f30
  sp : y.regs[4] = 0x123ff48
  tf : y.regs[7] = stackTF
  ret : memLoad y.ram 0x123ff48 64 = 0x2071d0

theorem bad_unwind (pc : x.pc = 0x200dc1) (sp : x.regs[4] = 0x123ff30)
    (bx : x.regs[3] = stackTF) (ret : memLoad x.ram 0x123ff48 64 = 0x2071d0) :
    Cert 5 x (fun y => Reschedule y ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  slot_step ip200dc1 with [bx]
  slot_step ip200dc4 with [sp]
  slot_step ip200dc8 with []
  · slot_guard []
  slot_step ip200dc9 with []
  · slot_guard []
  refine Cert.jump ip200dca 0x201f30 (by decide +kernel) (by decide) rfl ?_
  refine .done ⟨⟨rfl,?_,?_,ret⟩,rfl⟩
  · simp
  · simp

end Kernel.Proofs.Direct.SlotModel.SysTransition
