import Kernel.Proofs.ScheduleRunScan
import Kernel.Proofs.ScheduleRunSelect

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y z : View} {i : Fin 16}

theorem scan_blocked (pc : x.pc = 0x208546) (off : x.regs[14] = stride i) :
    Cert 2 x (fun y => y.pc = (if !(memLoad x.ram (fieldAddr i 688) 32 == 2)
      then 0x2085f0 else 0x208554) ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine Cert.issue DwordCompare.ip208546 rfl ?_ fun _ => ?_
  · change Inside Inputs (x.regs[14] + 0x20d4c0#64) 4
    rw [off,state_addr]
    exact (field_workspace i (off := 688) (n := 4) (by decide)).mono fun _ hp => .inl hp
  change Cert 1 ⟨0x20854e,x.regs,(cmpSpec (memLoad x.ram (x.regs[14]+0x20d4c0#64) 32)
    2).store x.flags,x.ram⟩ _
  refine Cert.jcc32 ip20854e 0x2085f0 0x208554 (by decide +kernel) rfl (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  change (if condHolds 5 (StatusFlags.ofRFLAGS ((cmpSpec
    (memLoad x.ram (x.regs[14]+0x20d4c0#64) 32) 2).store x.flags))
    then (0x2085f0 : Addr) else 0x208554) = _
  rw [StatusFlags.ofRFLAGS_store,neq_branch,off,state_addr]

theorem scan_runnable (pc : x.pc = 0x2085f0) (state : x.regs[2] = fieldAddr i 688)
    (idx : x.regs[13] = slotNum i) (run : memLoad x.ram (fieldAddr i 688) 32 = 1) :
    Cert 3 x (fun y => y.pc = 0x20860b ∧ y.regs[3] = slotNum i ∧
      y.regs[4] = x.regs[4] ∧ y.ram = x.ram) := by
  apply Cert.atPc pc
  refine Cert.issue ip2085f0 rfl ?_ fun _ => ?_
  · change Inside Inputs (x.regs[2] + 0#64) 4
    rw [state,BitVec.add_zero]
    exact (field_workspace i (off := 688) (n := 4) (by decide)).mono fun _ hp => .inl hp
  change Cert 2 ⟨0x2085f3,x.regs,(cmpSpec (memLoad x.ram (x.regs[2]+0#64) 32)
    1).store x.flags,x.ram⟩ _
  rw [state,BitVec.add_zero,run]
  have yes : condHolds 4 (cmpSpec 1#32 1) = true := by decide +kernel
  slot_step ip2085f3 with [Direct.PrepMap.cmov32X,StatusFlags.ofRFLAGS_store,yes,cmovSpec,idx,slot_low]
  refine Cert.jcc ip2085f7 0x20860b 0x2085f9 (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  have take : condHolds 4#4 (cmpSpec 1#32 1#32) = true := yes
  refine ⟨?_,by simp [take,slot_low],by simp,rfl⟩
  change (if condHolds 4 (StatusFlags.ofRFLAGS ((cmpSpec 1#32 1).store x.flags))
    then (0x20860b : Addr) else 0x2085f9) = _
  rw [StatusFlags.ofRFLAGS_store,yes]
  rfl

structure Found (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x20860b
  picked : y.regs[3] = slotNum i
  sp : y.regs[4] = x.regs[4]
  ram : y.ram = x.ram

theorem found_runnable (pc : x.pc = 0x208530) (idx : scanIndex x = slotNum i)
    (run : memLoad x.ram (fieldAddr i 688) 32 = 1) : Cert 9 x (Found i x) := by
  apply Cert.bind (m := 5) (scan_candidate pc idx)
  intro a ha
  apply Cert.bind (m := 3) (scan_blocked ha.pc ha.off)
  rintro b ⟨loc,regs,mem⟩
  have ip : b.pc = 0x2085f0 := by rw [loc,ha.ram,run]; rfl
  have state : b.regs[2] = fieldAddr i 688 := by rw [regs,ha.state]
  have index : b.regs[13] = slotNum i := by rw [regs,ha.idx]
  have active : memLoad b.ram (fieldAddr i 688) 32 = 1 := by rw [mem,ha.ram,run]
  apply (scan_runnable ip state index active).weaken
  rintro c ⟨ip',slot,sp,ram⟩
  exact ⟨ip',slot,sp.trans (by rw [regs]; exact ha.keep 4 (by decide) (by decide)),
    ram.trans (mem.trans ha.ram)⟩

structure Picked (i : Fin 16) (x y : View) : Prop where
  pc : y.pc = 0x201f43
  ax : y.regs[0] = slotNum i
  tf : y.regs[3] = x.regs[3]
  sp : y.regs[4] = 0x123ff20
  ram : y.ram = scanStack x

theorem scan_unwind (pc : y.pc = 0x20860b) (sp : y.regs[4] = 0x123fed0)
    (picked : y.regs[3] = slotNum i) (mem : y.ram = scanStack x)
    (ret : memLoad x.ram 0x123ff18 64 = 0x201f43) : Cert 9 y (Picked i x) := by
  have bx : memLoad y.ram 0x123fee8 64 = x.regs[3] := by rw [mem,scanStack_tf]
  have rd : memLoad y.ram 0x123ff18 64 = 0x201f43 := by rw [mem,scanStack_ret,ret]
  apply Cert.atPc pc
  slot_step ip20860b with [picked,slot_low]
  slot_step ip20860d with [sp]
  slot_step ip208611 with [bx]
  · slot_guard []
  slot_step ip208612 with []
  · slot_guard []
  slot_step ip208614 with []
  · slot_guard []
  slot_step ip208616 with []
  · slot_guard []
  slot_step ip208618 with []
  · slot_guard []
  slot_step ip20861a with []
  · slot_guard []
  refine Cert.retTo ip20861b 0x201f43 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard []
  · exact rd
  apply Cert.done
  exact ⟨rfl,by simp,by simpa using bx,by simp,mem⟩

theorem pick_first (pc : x.pc = 0x208510) (sp : x.regs[4] = 0x123ff18)
    (ret : memLoad x.ram 0x123ff18 64 = 0x201f43)
    (boot : memLoad x.ram 0x20d1f0 32 = 0xffffffff)
    (run : memLoad x.ram (fieldAddr 0 688) 32 = 1) :
    Cert 30 x (Picked 0 x) := by
  apply Cert.bind (m := 18) (scan_start pc sp)
  intro y h
  have active : memLoad y.ram (fieldAddr 0 688) 32 = 1 := by rw [h.ram,scanStack_state,run]
  apply Cert.bind (m := 9) (found_runnable h.pc (h.first boot) active)
  intro z hz
  exact scan_unwind hz.pc (hz.sp.trans h.sp) hz.picked (hz.ram.trans h.ram) ret

end Kernel.Proofs.Direct.SlotModel.Schedule
