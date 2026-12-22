import Kernel.Proofs.ScheduleRunSelect
import Kernel.Proofs.ScheduleRunFxCall

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum slot_stride proc_addr)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {i j : Fin 16} {x y z : View} {m : Ram} {target ret arg : Addr} {r s : Regs}

structure Locals (i : Fin 16) (r : Regs) : Prop where
  tf : r[3] = stackTF
  off : r[12] = stride i
  idx : r[14] = slotNum i

theorem Locals.keep (h : Locals i r) (eq : KeepsRegs [0,1,2,4,6,7,8,9,10,11,15] r s) :
    Locals i s :=
  ⟨(eq 3 (by decide) (by decide)).trans h.tf,(eq 12 (by decide) (by decide)).trans h.off,
    (eq 14 (by decide) (by decide)).trans h.idx⟩

theorem Locals.afterRet (h : Locals i r) (eq : KeepsRegs [4] r s) : Locals i s :=
  ⟨(eq 3 (by decide) (by decide)).trans h.tf,(eq 12 (by decide) (by decide)).trans h.off,
    (eq 14 (by decide) (by decide)).trans h.idx⟩

structure AtCall (i : Fin 16) (m : Ram) (target ret arg : Addr) (y : View) : Prop where
  pc : y.pc = target
  sp : y.regs[4] = 0x123ff18
  src : y.regs[7] = arg
  saved : Locals i y.regs
  ram : y.ram = memStore m 0x123ff18 ret
  word : memLoad y.ram 0x123ff18 64 = ret

theorem AtCall.frame (h : AtCall i m target ret arg y) :
    Frame (fun p => ¬ Window 0x123ff18 8 p) m y.ram := by
  rw [h.ram]
  exact Frame.afterWrite _ _ _ (.refl _) (by decide) fun _ away lo hi => away ⟨lo,hi⟩

theorem OwnerTest.locals (h : OwnerTest i x y) (tf : x.regs[3] = stackTF) :
    Locals i y.regs :=
  ⟨h.tf.trans tf,h.off,h.idx⟩

structure OwnerMiss (i : Fin 16) (m : Ram) (z : View) : Prop where
  pc : z.pc = if owner m == 0xffffffff then 0x201f88 else 0x201f75
  sp : z.regs[4] = 0x123ff20
  ax : z.regs[0] = (owner m).setWidth 64
  dst : z.regs[15] = procAddr i
  saved : Locals i z.regs
  ram : z.ram = m

theorem owner_miss (h : OwnerTest i x y) (tf : x.regs[3] = stackTF)
    (sp : x.regs[4] = 0x123ff20) (ne : owner x.ram ≠ (slotNum i).setWidth 32) :
    Cert 3 y (OwnerMiss i x.ram) := by
  have pc : y.pc = 0x201f68 := by rw [h.pc,beq_eq_false_iff_ne.mpr ne]; rfl
  apply Cert.atPc pc
  slot_step ip201f68 with [h.off,proc_addr]
  slot_step ip201f70 with []
  refine Cert.jcc ip201f73 0x201f88 0x201f75 (by decide +kernel) rfl (by decide) rfl ?_
  apply Cert.done
  refine ⟨?_,by simpa using h.sp.trans sp,by simpa using h.ax,?_,(h.locals tf).keep ?_,h.mem⟩
  · change (if condHolds 4 (StatusFlags.ofRFLAGS
      ((cmpSpec (y.regs[0].setWidth 32) 0xffffffff).store y.flags))
      then (0x201f88 : Addr) else 0x201f75) = _
    have eq (a b : BitVec 32) : condHolds 4 (cmpSpec a b) = (a == b) := cmpSpec_ZF a b
    rw [StatusFlags.ofRFLAGS_store,eq,h.ax]
    simp
  · simp
  · intro n hn away
    simp at away
    simp (disch := omega)

theorem save_call (h : OwnerMiss i m x) (old : owner m = (slotNum j).setWidth 32) :
    Cert 3 x (fun y => AtCall i m 0x2074b0 0x201f88 (procAddr j) y ∧
      y.regs[15] = procAddr i) := by
  have none : ((slotNum j).setWidth 32 == 0xffffffff) = false := by
    have neq := slot_found j
    rw [neq_branch] at neq
    simpa using neq
  have pc : x.pc = 0x201f75 := by rw [h.pc,old,none]; rfl
  have ax : x.regs[0] = slotNum j := by rw [h.ax,old,slot_low]
  apply Cert.atPc pc
  slot_step ip201f75 with [ax,slot_stride]
  slot_step ip201f7c with [proc_addr]
  refine Cert.call ip201f83 0x2074b0 0x201f88 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [h.sp]
  apply Cert.done
  refine ⟨⟨rfl,by simp [h.sp],by simp,h.saved.keep ?_,
    by simp [h.sp,h.ram],by simp [h.sp,word64_at]⟩,by simpa using h.dst⟩
  intro n hn away
  simp at away
  simp (disch := omega)

theorem restore_call (pc : x.pc = 0x201f88) (sp : x.regs[4] = 0x123ff20)
    (dst : x.regs[15] = procAddr i) (saved : Locals i x.regs) :
    Cert 2 x (AtCall i x.ram 0x2074c0 0x201f90 (procAddr i)) := by
  apply Cert.atPc pc
  slot_step ip201f88 with [dst]
  refine Cert.call ip201f8b 0x2074c0 0x201f90 (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  apply Cert.done
  refine ⟨rfl,by simp [sp],by simp,saved.keep ?_,by simp [sp],by simp [sp,word64_at]⟩
  intro n hn away
  simp at away
  simp (disch := omega)

theorem OwnerMiss.restore (h : OwnerMiss i m x) (empty : owner m = 0xffffffff) :
    Cert 2 x (AtCall i m 0x2074c0 0x201f90 (procAddr i)) := by
  have pc : x.pc = 0x201f88 := by simp [h.pc,empty]
  rw [← h.ram]
  exact restore_call pc h.sp h.dst h.saved

structure AtCurrent (i : Fin 16) (m : Ram) (x : View) : Prop where
  pc : x.pc = 0x201f97
  sp : x.regs[4] = 0x123ff20
  saved : Locals i x.regs
  ram : x.ram = m
  owned : owner m = (slotNum i).setWidth 32

theorem OwnerTest.hit (h : OwnerTest i x y) (tf : x.regs[3] = stackTF)
    (sp : x.regs[4] = 0x123ff20) (same : owner x.ram = (slotNum i).setWidth 32) :
    AtCurrent i x.ram y :=
  ⟨by simp [h.pc,same],h.sp.trans sp,h.locals tf,h.mem,same⟩

def setOwner (m : Ram) (i : Fin 16) := memStore m 0x20d1f8 ((slotNum i).setWidth 32)

theorem write_owner (pc : x.pc = 0x201f90) (sp : x.regs[4] = 0x123ff20)
    (saved : Locals i x.regs) : Cert 1 x (AtCurrent i (setOwner x.ram i)) := by
  apply Cert.atPc pc
  slot_step ip201f90 with [saved.idx]
  · exact fpuOwner
  apply Cert.done
  refine ⟨rfl,sp,saved,rfl,?_⟩
  exact read_back _ _ _ rfl (by decide)

end Kernel.Proofs.Direct.SlotModel.Schedule
