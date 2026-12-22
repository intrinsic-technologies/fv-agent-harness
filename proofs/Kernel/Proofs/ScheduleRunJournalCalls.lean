import Kernel.Proofs.ScheduleRunJournals

namespace Kernel.Proofs.Direct.SlotModel.Schedule.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum slot_stride proc_addr)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {i j : Fin 16} {x y : View} {m : Ram} {a : Addr}

theorem save_call (h : OwnerMiss i m x) (old : owner m = (slotNum j).setWidth 32) :
    Proof 3 x (fun y => AtCall i m 0x2074b0 0x201f88 (procAddr j) y ∧
      y.regs[15] = procAddr i) := by
  have none : ((slotNum j).setWidth 32 == 0xffffffff) = false := by
    have neq := slot_found j
    rw [neq_branch] at neq
    simpa using neq
  have pc : x.pc = 0x201f75 := by rw [h.pc,old,none]; rfl
  have ax : x.regs[0] = slotNum j := by rw [h.ax,old,slot_low]
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip201f75 rfl sameMx) with [ax,slot_stride,Direct.Form.mulImm32,Direct.Form.mul_value]
  slot_avoid_step (stamp _ _ ip201f7c rfl sameMx) with [proc_addr]
  refine AvoidCert.call (stamp _ _ ip201f83 rfl sameMx) 0x2074b0 0x201f88 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [h.sp]
  · apply stack <;> simp [h.sp]
  apply AvoidCert.done
  refine ⟨⟨rfl,by simp [h.sp],by simp,h.saved.keep ?_,
    by simp [h.sp,h.ram],by simp [h.sp,word64_at]⟩,by simpa using h.dst⟩
  intro n hn away
  simp at away
  simp (disch := omega)

theorem restore_call (pc : x.pc = 0x201f88) (sp : x.regs[4] = 0x123ff20)
    (dst : x.regs[15] = procAddr i) (saved : Locals i x.regs) :
    Proof 2 x (AtCall i x.ram 0x2074c0 0x201f90 (procAddr i)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip201f88 rfl sameMx) with [dst]
  refine AvoidCert.call (stamp _ _ ip201f8b rfl sameMx) 0x2074c0 0x201f90 (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · apply stack <;> simp [sp]
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp,saved.keep ?_,by simp [sp],by simp [sp,word64_at]⟩
  intro n hn away
  simp at away
  simp (disch := omega)

theorem root_call (h : RootTest i m x) (ne : current m ≠ (slotNum i).setWidth 32)
    (root : memLoad m (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i) :
    Proof 2 x (AtCall i m 0x2074ec 0x201fad (c6iMetalLayout.slotPml4 i)) := by
  have pc : x.pc = 0x201fa0 := by rw [h.pc,beq_eq_false_iff_ne.mpr ne]; rfl
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip201fa0 rfl sameMx) with [h.saved.off,root_field]
  · exact (field_workspace i (off := 728) (n := 8) (by decide)).mono fun _ hp => .inl hp
  refine AvoidCert.call (stamp _ _ ip201fa8 rfl sameMx) 0x2074ec 0x201fad (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [h.sp]
  · apply stack <;> simp [h.sp]
  apply AvoidCert.done
  refine ⟨rfl,by simp [h.sp],by simp [h.ram,root],h.saved.keep ?_,
    by simp [h.sp,h.ram],by simp [h.sp,word64_at]⟩
  intro n hn away
  simp at away
  simp (disch := omega)

theorem segments_call (pc : x.pc = 0x201fad) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) (fs : memLoad x.ram (fieldAddr i 736) 64 = a) :
    Proof 2 x (AtCall i x.ram 0x2074fa 0x201fba a) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip201fad rfl sameMx) with [saved.off,fs_field]
  · exact (field_workspace i (off := 736) (n := 8) (by decide)).mono fun _ hp => .inl hp
  refine AvoidCert.call (stamp _ _ ip201fb5 rfl sameMx) 0x2074fa 0x201fba (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · apply stack <;> simp [sp]
  apply AvoidCert.done
  refine ⟨rfl,by simp [sp],by simp [fs],saved.keep ?_,by simp [sp],by simp [sp,word64_at]⟩
  intro n hn away
  simp at away
  simp (disch := omega)

end Kernel.Proofs.Direct.SlotModel.Schedule.Journal
