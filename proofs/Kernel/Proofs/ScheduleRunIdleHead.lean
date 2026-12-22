import Kernel.Proofs.ScheduleRunIdleSites
import Kernel.Proofs.ScheduleRunRoundEntry

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)

variable {x y : View} {ret : Addr}

structure IdleHead (ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x201f10
  sp : x.regs[4] = 0x123ff00
  tf : x.regs[3] = stackTF
  save : memLoad x.ram 0x123ff08 64 = stackTF
  resume : memLoad x.ram 0x123ff18 64 = 0x201f50
  outer : memLoad x.ram 0x123ff48 64 = ret

structure IdlePoll (ret : Addr) (x : View) : Prop where
  pc : x.pc = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip
  sp : x.regs[4] = 0x123fef8
  tf : x.regs[3] = stackTF
  back : memLoad x.ram 0x123fef8 64 = 0x201f15
  save : memLoad x.ram 0x123ff08 64 = stackTF
  resume : memLoad x.ram 0x123ff18 64 = 0x201f50
  outer : memLoad x.ram 0x123ff48 64 = ret

theorem IdlePoll.matched (h : IdlePoll ret x) (mt : Matches x y) : IdlePoll ret y :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs,h.sp],by rw [mt.regs,h.tf],
    (mt.mem.load (n := 64) (by direct_bounds)).trans h.back,
    (mt.mem.load (n := 64) (by direct_bounds)).trans h.save,
    (mt.mem.load (n := 64) (by direct_bounds)).trans h.resume,
    (mt.mem.load (n := 64) (by direct_bounds)).trans h.outer⟩

def idleStack (x : View) : Ram :=
  memStore (memStore (memStore (memStore x.ram 0x123ff18 0x201f50#64)
    0x123ff10 x.regs[5]) 0x123ff08 x.regs[3]) 0x123ff00 x.regs[0]

theorem idle_stack_frame (x : View) : Frame OutsideScan x.ram (idleStack x) := by
  have fr : Frame (fun p => ¬ Window 0x123fee0 104 p) x.ram (idleStack x) := by
    direct_frame [idleStack]
  exact fr.mono fun _ hp => hp.2

theorem idle_head (pc : x.pc = 0x201f4b) (sp : x.regs[4] = 0x123ff20)
    (tf : x.regs[3] = stackTF) (outer : memLoad x.ram 0x123ff48 64 = ret) :
    Registry.PC.Journal.Cert 6 x (fun y => IdleHead ret y ∧ Frame OutsideScan x.ram y.ram) := by
  have code : Registry.PC.Journal.Cert 6 x (fun y =>
      y.pc = 0x201f10 ∧ y.regs[4] = 0x123ff00 ∧ y.regs[3] = stackTF ∧ y.ram = idleStack x) := by
    refine AvoidCert.call (mark _ _ ip201f4b rfl unchanged) 0x201f00 0x201f50
      (by decide +kernel) rfl (by decide) pc ?_ ?_ ?_
    all_goals try direct_normalize
    · slot_guard [sp]
    · apply Registry.PC.Journal.above <;> simp [sp]
    slot_avoid_step (mark _ _ ip201f00 rfl unchanged) with [sp]
    · slot_guard [sp]
    · exact Registry.PC.Journal.above (by decide) (by decide)
    slot_avoid_step (mark _ _ ip201f01 rfl unchanged) with [sp]
    slot_avoid_step (mark _ _ ip201f04 rfl unchanged) with [sp]
    · slot_guard [sp]
    · exact Registry.PC.Journal.above (by decide) (by decide)
    slot_avoid_step (mark _ _ ip201f05 rfl unchanged) with [sp]
    · slot_guard [sp]
    · exact Registry.PC.Journal.above (by decide) (by decide)
    slot_avoid_step (mark _ _ ip201f06 rfl unchanged) with [Direct.Form.nop]
    apply AvoidCert.done
    exact ⟨rfl,by simp,by simpa using tf,by simp [idleStack]⟩
  apply Registry.PC.Journal.Cert.weaken code
  rintro y ⟨ip,top,bx,mem⟩
  have fr : Frame OutsideScan x.ram y.ram := by rw [mem]; exact idle_stack_frame x
  refine ⟨⟨ip,top,bx,?_,?_,(fr.load (n := 64) scan_outer).trans outer⟩,fr⟩
  · rw [mem]
    direct_readback [idleStack,tf]
  rw [mem]
  direct_readback [idleStack]

theorem idle_call (h : IdleHead ret x) :
    Registry.PC.Journal.Cert 1 x (fun y => IdlePoll ret y ∧ Frame OutsideScan x.ram y.ram) := by
  refine AvoidCert.call (mark _ _ ip201f10 rfl unchanged) 0x201e60 0x201f15
    (by decide +kernel) rfl (by decide) h.pc ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [h.sp]
  · apply Registry.PC.Journal.above <;> simp [h.sp]
  apply AvoidCert.done
  refine ⟨⟨idle_pin.symm,by simp [h.sp],by simpa using h.tf,?_,?_,?_,?_⟩,?_⟩
  · direct_readback [h.sp]
  · direct_readback [h.sp]
    exact h.save
  · direct_readback [h.sp]
    exact h.resume
  · direct_readback [h.sp]
    exact h.outer
  have fr : Frame (fun p => ¬ Window 0x123fee0 104 p) x.ram
      (memStore x.ram 0x123fef8 0x201f15#64) := by
    direct_frame []
  simp only [h.sp]
  change Frame OutsideScan x.ram (memStore x.ram 0x123fef8 0x201f15#64)
  exact fr.mono fun _ hp => hp.2

end Kernel.Proofs.Direct.SlotModel.Schedule
