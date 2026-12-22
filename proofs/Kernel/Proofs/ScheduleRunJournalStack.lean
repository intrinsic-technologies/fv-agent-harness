import Kernel.Proofs.ScheduleRunJournals

namespace Kernel.Proofs.Direct.SlotModel.Schedule.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum slot_stride proc_addr)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {i j : Fin 16} {x y : View} {m : Ram} {a : Addr}

theorem start (pc : x.pc = 0x20815d) (sp : x.regs[4] = 0x123ffd0) : Proof 7 x (First x) := by
  apply AvoidCert.atPc pc
  refine AvoidCert.call (stamp _ _ ip20815d rfl sameMx) 0x2071d5 0x208162 (by decide +kernel) (by decide) (by decide)
    rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · apply stack <;> simp [sp]
  slot_avoid_step (stamp _ _ ip2071d5 rfl sameMx) with [sp,Direct.Form.signed32]
  slot_avoid_step (stamp _ _ ip2071dc rfl sameMx) with [sp]
  refine AvoidCert.call (stamp _ _ ip2071df rfl sameMx) 0x2020a0 0x2071e4 (by decide +kernel) (by decide) (by decide)
    rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · apply stack <;> simp
  slot_avoid_step (stamp _ _ ip2020a0 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2020a1 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2020a4 rfl sameMx) with [sp]
  · slot_guard [sp]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl,?_⟩
  · simp
  · simp
  · intro j hj keep
    simp at keep
    by_cases bp : j = 5
    · subst j
      direct_readback [sp]
    · simp [Ne.symm keep.1,Ne.symm keep.2,Ne.symm bp]
  · simp [firstStack]

theorem call_pick (pc : x.pc = 0x201f30) (sp : x.regs[4] = 0x123ff48)
    (tf : x.regs[7] = 0x123ff50) : Proof 8 x (Direct.Schedule.Pick x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip201f30 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip201f31 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip201f34 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip201f36 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip201f38 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip201f3a rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip201f3b rfl sameMx) with [sp]
  refine AvoidCert.call (stamp _ _ ip201f3e rfl sameMx) 0x208510 0x201f43 (by decide +kernel) (by decide) (by decide)
    rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · apply stack <;> simp
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,rfl,?_⟩
  · simp [tf]
  · simp
  · simp
  · intro j hj keep
    simp at keep
    simp [Ne.symm keep.1,Ne.symm keep.2.1,Ne.symm keep.2.2]
  · simp [Direct.Schedule.pickStack]

theorem scan_enter (pc : x.pc = 0x208510) (sp : x.regs[4] = 0x123ff18) :
    Proof 8 x (ScanSaved x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip208510 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip208511 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip208514 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip208516 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip208518 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip20851a rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip20851c rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact stack (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip20851d rfl sameMx) with [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  apply AvoidCert.done
  exact ⟨rfl,by simp,by simp,by simp [scanSave]⟩

theorem scan_seed (h : ScanSaved x y) : Proof 4 y (ScanReady x) := by
  have rd : memLoad y.ram 0x20d1f0 32 = memLoad x.ram 0x20d1f0 32 := by
    rw [h.ram]
    direct_readback [scanSave]
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ ip208521 rfl sameMx) with []
  · exact currentSlot.mono fun _ hp => hp.input
  slot_avoid_step (stamp _ _ ip208527 rfl sameMx) with []
  slot_avoid_step (stamp _ _ ip208529 rfl sameMx) with [Direct.PrepCert.Form.xor32X]
  slot_avoid_step (stamp _ _ ip20852c rfl sameMx) with [h.bp]
  · slot_guard [h.bp]
  · exact stack (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simpa using h.sp,by simpa using h.bp,?_,by simp,?_⟩
  · simp [scanBase]
    exact congrArg (fun v : BitVec 32 => (v + 1).setWidth 64) rd
  · simp [scanStack,scanBase]
    change memStore y.ram 0x123fee0 (scanBase y.ram) =
      memStore (scanSave x) 0x123fee0 (scanBase x.ram)
    rw [scanBase,scanBase,rd,h.ram]

end Kernel.Proofs.Direct.SlotModel.Schedule.Journal
