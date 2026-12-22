import Kernel.Proofs.ScheduleRunIdleHead
import Kernel.Proofs.ScheduleRunRoundPop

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

variable {x y : View} {ret : Addr} {v : Fin 16}

structure IdleChosen (v : Fin 16) (ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x201f53
  idx : x.regs[14] = slotNum v
  sp : x.regs[4] = 0x123ff20
  tf : x.regs[3] = stackTF
  outer : memLoad x.ram 0x123ff48 64 = ret

theorem IdleChosen.matched (h : IdleChosen v ret x) (mt : Matches x y) : IdleChosen v ret y :=
  ⟨mt.pc.trans h.pc,by rw [mt.regs,h.idx],by rw [mt.regs,h.sp],by rw [mt.regs,h.tf],
    (mt.mem.load (n := 64) (by direct_bounds)).trans h.outer⟩

theorem IdleChosen.index (h : IdleChosen v ret x) : SelectedIndex v x x :=
  ⟨h.pc,h.idx,rfl,rfl,rfl⟩

theorem idle_miss (h : ScanReturn true ret 0xffffffff x) :
    Registry.PC.Journal.Cert 3 x (fun y => IdleHead ret y ∧ y.ram = x.ram) := by
  have pc : x.pc = 0x201f15 := h.pc
  have ax : x.regs[0].setWidth 32 = 0xffffffff := by rw [h.ax]; rfl
  have no : condHolds 5#4 (cmpSpec 0xffffffff#32 0xffffffff#32) = false := by decide +kernel
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip201f15 rfl unchanged) with [ax]
  slot_avoid_step (mark _ _ ip201f18 rfl unchanged) with
    [Direct.PrepMap.cmov32,StatusFlags.ofRFLAGS_store,no,h.tf,stackTF]
  refine AvoidCert.jcc (mark _ _ ip201f1b rfl unchanged) 0x201f10 0x201f1d
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨⟨?_,by simp; exact h.sp,?_,(h.head rfl).1,(h.head rfl).2,h.outer⟩,rfl⟩
  · change (if condHolds 4 (StatusFlags.ofRFLAGS
      ((cmpSpec 0xffffffff#32 0xffffffff).store x.flags))
      then (0x201f10 : Addr) else 0x201f1d) = _
    rw [StatusFlags.ofRFLAGS_store]
    rfl
  simp [stackTF]

theorem idle_hit (h : ScanReturn true ret (slotNum v) x) :
    Registry.PC.Journal.Cert 3 x (fun y =>
      y.pc = 0x201f1d ∧ y.regs[3] = slotNum v ∧ y.regs[4] = 0x123ff00 ∧ y.ram = x.ram) := by
  have pc : x.pc = 0x201f15 := h.pc
  have yes : condHolds 5#4 (cmpSpec ((slotNum v).setWidth 32) 0xffffffff#32) = true := slot_found v
  have no : condHolds 4 (cmpSpec ((slotNum v).setWidth 32) 0xffffffff) = false :=
    (by decide +kernel : ∀ i : Fin 16,
      condHolds 4 (cmpSpec ((slotNum i).setWidth 32) 0xffffffff) = false) v
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip201f15 rfl unchanged) with [h.ax]
  slot_avoid_step (mark _ _ ip201f18 rfl unchanged) with
    [Direct.PrepMap.cmov32,StatusFlags.ofRFLAGS_store,yes,h.ax,slot_low]
  refine AvoidCert.jcc (mark _ _ ip201f1b rfl unchanged) 0x201f10 0x201f1d
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simp,by simp; exact h.sp,rfl⟩
  change (if condHolds 4 (StatusFlags.ofRFLAGS
    ((cmpSpec ((slotNum v).setWidth 32) 0xffffffff).store x.flags))
    then (0x201f10 : Addr) else 0x201f1d) = _
  rw [StatusFlags.ofRFLAGS_store,no]
  rfl

theorem idle_unwind (pc : x.pc = 0x201f1d) (bx : x.regs[3] = slotNum v)
    (sp : x.regs[4] = 0x123ff00) (save : memLoad x.ram 0x123ff08 64 = stackTF)
    (resume : memLoad x.ram 0x123ff18 64 = 0x201f50)
    (outer : memLoad x.ram 0x123ff48 64 = ret) :
    Registry.PC.Journal.Cert 6 x (fun y => IdleChosen v ret y ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip201f1d rfl unchanged) with [bx,slot_low]
  slot_avoid_step (mark _ _ ip201f1f rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip201f23 rfl unchanged) with [sp,save]
  · slot_guard [sp]
  slot_avoid_step (mark _ _ ip201f24 rfl unchanged) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (mark _ _ ip201f25 rfl unchanged) 0x201f50 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · exact resume
  slot_avoid_step (mark _ _ ip201f50 rfl unchanged) with [Direct.PrepCert.Form.move32X,slot_low]
  apply AvoidCert.done
  exact ⟨⟨rfl,by simp,by simp,by simpa using save,outer⟩,rfl⟩

end Kernel.Proofs.Direct.SlotModel.Schedule
