import Kernel.Proofs.ScheduleRunOwner
import Kernel.Proofs.ProcessRunGetpid

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum proc_addr)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_workspace)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i : Fin 16} {x y : View} {m : Ram} {a : Addr}

def current (m : Ram) : BitVec 32 := memLoad m 0x20d1f0 32

structure RootTest (i : Fin 16) (m : Ram) (x : View) : Prop where
  pc : x.pc = if current m == (slotNum i).setWidth 32 then 0x201fc1 else 0x201fa0
  sp : x.regs[4] = 0x123ff20
  saved : Locals i x.regs
  ram : x.ram = m
  owned : owner m = (slotNum i).setWidth 32

theorem test_current (h : AtCurrent i m x) : Cert 2 x (RootTest i m) := by
  apply Cert.atPc h.pc
  refine Cert.issue DwordCompare.ip201f97 rfl ?_ fun _ => ?_
  · exact currentSlot.mono fun _ hp => hp.input
  change Cert 1 ⟨0x201f9e,x.regs,(cmpSpec (current x.ram)
      (x.regs[14].setWidth 32)).store x.flags,x.ram⟩ _
  refine Cert.jcc ip201f9e 0x201fc1 0x201fa0 (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,h.sp,h.saved,h.ram,h.owned⟩
  change (if condHolds 4 (StatusFlags.ofRFLAGS
      ((cmpSpec (current x.ram) (x.regs[14].setWidth 32)).store x.flags))
      then (0x201fc1 : Addr) else 0x201fa0) = _
  have eq (a b : BitVec 32) : condHolds 4 (cmpSpec a b) = (a == b) := cmpSpec_ZF a b
  rw [StatusFlags.ofRFLAGS_store,eq,h.ram,h.saved.idx]

theorem root_field (i : Fin 16) : stride i + 0x20d4e8#64 = fieldAddr i 728 := by
  change stride i + (0x20d210#64 + 0x2d8) = procAddr i + 0x2d8
  rw [← BitVec.add_assoc,proc_addr]

theorem fs_field (i : Fin 16) : stride i + 0x20d4f0#64 = fieldAddr i 736 := by
  change stride i + (0x20d210#64 + 0x2e0) = procAddr i + 0x2e0
  rw [← BitVec.add_assoc,proc_addr]

theorem root_call (h : RootTest i m x) (ne : current m ≠ (slotNum i).setWidth 32)
    (root : memLoad m (fieldAddr i 728) 64 = c6iMetalLayout.slotPml4 i) :
    Cert 2 x (AtCall i m 0x2074ec 0x201fad (c6iMetalLayout.slotPml4 i)) := by
  have pc : x.pc = 0x201fa0 := by rw [h.pc,beq_eq_false_iff_ne.mpr ne]; rfl
  apply Cert.atPc pc
  slot_step ip201fa0 with [h.saved.off,root_field]
  · exact (field_workspace i (off := 728) (n := 8) (by decide)).mono fun _ hp => .inl hp
  refine Cert.call ip201fa8 0x2074ec 0x201fad (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [h.sp]
  apply Cert.done
  refine ⟨rfl,by simp [h.sp],by simp [h.ram,root],h.saved.keep ?_,
    by simp [h.sp,h.ram],by simp [h.sp,word64_at]⟩
  intro n hn away
  simp at away
  simp (disch := omega)

theorem segments_call (pc : x.pc = 0x201fad) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) (fs : memLoad x.ram (fieldAddr i 736) 64 = a) :
    Cert 2 x (AtCall i x.ram 0x2074fa 0x201fba a) := by
  apply Cert.atPc pc
  slot_step ip201fad with [saved.off,fs_field]
  · exact (field_workspace i (off := 736) (n := 8) (by decide)).mono fun _ hp => .inl hp
  refine Cert.call ip201fb5 0x2074fa 0x201fba (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  apply Cert.done
  refine ⟨rfl,by simp [sp],by simp [fs],saved.keep ?_,by simp [sp],by simp [sp,word64_at]⟩
  intro n hn away
  simp at away
  simp (disch := omega)

structure AtRestore (i : Fin 16) (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x201fc1
  sp : x.regs[4] = 0x123ff20
  saved : Locals i x.regs
  ram : x.ram = m
  active : current m = (slotNum i).setWidth 32
  owned : owner m = (slotNum i).setWidth 32

theorem RootTest.hit (h : RootTest i m x) (same : current m = (slotNum i).setWidth 32) :
    AtRestore i m x :=
  ⟨by simp [h.pc,same],h.sp,h.saved,h.ram,same,h.owned⟩

def setCurrent (m : Ram) (i : Fin 16) := memStore m 0x20d1f0 ((slotNum i).setWidth 32)

theorem write_current (pc : x.pc = 0x201fba) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) (owned : owner x.ram = (slotNum i).setWidth 32) :
    Cert 1 x (AtRestore i (setCurrent x.ram i)) := by
  apply Cert.atPc pc
  slot_step ip201fba with [saved.idx]
  · exact currentSlot
  apply Cert.done
  refine ⟨rfl,sp,saved,rfl,read_back _ _ _ rfl (by decide),?_⟩
  unfold owner setCurrent
  rw [read_past _ _ _ _ _ (by decide)]
  exact owned

end Kernel.Proofs.Direct.SlotModel.Schedule
