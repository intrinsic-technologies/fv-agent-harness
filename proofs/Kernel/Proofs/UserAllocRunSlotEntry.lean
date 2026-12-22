import Kernel.Proofs.UserAllocRunSlotSites
import Kernel.Proofs.UserAllocRunHugeCall
import Kernel.Proofs.UserAllocRunMunmap

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserAlloc
open Kernel.Proofs.Direct.UserAlloc (Header Checked alignment_jump HugeCaller Clamped)
open Kernel.Proofs.Direct.UserMap (sub64 sub_value imul32Imm32 imul_value proc_slot32)

variable {s ret : Addr} {x : View} {i : Fin 16}

theorem munmap_align (pc : x.pc = 0x201340) (h : Header 0x123ff10 ret x) :
    Cert 5 x (Checked 0x123ff10 x
      (if x.regs[6].toNat % 4096 = 0 then 0x20134d else 0x201358)) := by
  have top : x.regs[4] = 0x123ff18#64 := h.sp
  apply Cert.atPc pc
  slot_step ip201340 with [top]
  · refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact .inr (.inl ⟨by omega,by omega⟩)
  slot_step ip201341 with [top]
  slot_step ip201344 with []
  slot_step ip201347 with []
  refine Cert.jcc ip20134b 0x201358 0x20134d (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨?_,?_,rfl,?_⟩
  · simp [alignment_jump]
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem huge_capacity (h : HugeCaller i s ret x) (hi : s.toNat + 8 ≤ 0x1240000) :
    Cert 14 x (Clamped i s x) := by
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have low := h.lowerStack
  have new : Inside Workspace s 8 :=
    ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩
  apply Cert.atPc h.pc
  slot_step ip207830 with [off]
  · exact new
  slot_step ip207831 with [off]
  slot_step ip207834 with []
  slot_step ip207839 with [h.proc,sub64,sub_value]
  slot_step ip20783c with []
  slot_step ip207840 with [imul32Imm32,imul_value,proc_slot32]
  slot_step ip207846 with [UserImage.size_address,h.read]
  · exact UserImage.size_input i
  slot_step ip20784e with [h.read]
  refine Cert.jcc ip207855 0x20785b 0x207857 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  simp only [UserImage.slot_nonempty,↓reduceIte]
  slot_step ip20785b with []
  slot_step ip207862 with []
  slot_step ip207866 with []
  slot_step ip20786d with []
  slot_step ip207872 with []
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
    exact UserImage.clamp i
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

end UserAlloc
slot_rule UserAlloc.munmap_len
namespace UserAlloc
open Kernel.Proofs.Direct.UserAlloc (Header Checked saved Tail Invalid Clamped HugeReturned huge_extent
  WrapperPost dispatch_header)
open Kernel.Proofs.Direct.ProcessRun (entryAddr)
variable {s ret : Addr} {x y : View} {i : Fin 16}

theorem munmap_tail (h : Header s ret x) (g : Checked s x 0x201352 y) :
    Cert 2 y (Tail s x) := by
  have area : Inside Inputs s 8 := h.lower.mono fun _ => .inl
  apply Cert.atPc g.rip
  slot_step ip201352 with []
  · rw [g.sp]; exact area
  refine Cert.jump ip201353 0x20ba90 (by decide +kernel) (by decide) rfl ?_
  apply Cert.done
  refine ⟨rfl,?_,g.ram,?_⟩
  · simp [g.sp]
  · intro j hj keep
    simp at keep
    obtain ⟨a,b⟩ := keep
    by_cases bp : j = 5
    · subst j
      simp [g.sp,g.ram,saved,word64_at]
    · simp [Ne.symm b,Ne.symm bp]
      exact g.regs j hj (by simp [a,b,bp])

theorem munmap_invalid (h : Header s ret x) (g : Checked s x 0x201358 y) :
    Cert 3 y (Invalid s ret x) := by
  have area : Inside Inputs s 8 := h.lower.mono fun _ => .inl
  apply Cert.atPc g.rip
  slot_step ip201358 with [g.sp]
  slot_step ip20135f with []
  · rw [g.sp]; exact area
  refine Cert.retTo ip201360 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,g.sp] using h.upper
  · simpa [View.sp,View.reg,g.sp,g.ram] using h.readback
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [View.put,View.sp,View.reg,g.sp,BitVec.add_assoc]
  · simp [View.put]
  · intro j hj keep
    simp at keep
    obtain ⟨a,b⟩ := keep
    by_cases bp : j = 5
    · subst j
      simp [View.put,g.sp,g.ram,saved,word64_at]
    · simp [View.put,Ne.symm a,Ne.symm b,Ne.symm bp]
      exact g.regs j hj (by simp [a,b,bp])
  · rw [show y.ram = saved s x from g.ram]
    exact h.frame

theorem huge_return (h : Header s ret x) (g : Clamped i s x y) :
    Cert 3 y (HugeReturned i s ret x) := by
  have area : Inside Inputs s 8 := h.lower.mono fun _ => .inl
  apply Cert.atPc g.pc
  slot_step ip207876 with []
  slot_step ip20787a with []
  · rw [g.sp]; exact area
  refine Cert.retTo ip20787b ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,g.sp] using h.upper
  · simpa [View.sp,View.reg,g.sp,g.ram] using h.readback
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_⟩
  · simp [View.put,View.sp,View.reg,g.sp,BitVec.add_assoc]
  · simp [View.put]
    change y.regs[0] <<< 21 = _
    rw [g.pages,huge_extent]
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c,d⟩ := keep
    by_cases bp : j = 5
    · subst j
      simp [View.put,g.sp,g.ram,saved,word64_at]
    · simp [View.put,Ne.symm a,Ne.symm c,Ne.symm bp]
      exact g.regs j hj (by simp [a,b,c,d,bp])
  · rw [g.ram]
    exact h.frame

theorem munmap_entry (pc : x.pc = 0x201340) (h : Header 0x123ff10 ret x) :
    Cert (if x.regs[6].toNat % 4096 = 0 then (if x.regs[2] = 0 then 10 else 9) else 8) x
      (if x.regs[6].toNat % 4096 = 0 ∧ x.regs[2] ≠ 0 then Tail 0x123ff10 x else Invalid 0x123ff10 ret x) := by
  have a := munmap_align pc h
  by_cases ha : x.regs[6].toNat % 4096 = 0
  · rw [ite_eq_left ha] at a
    by_cases hl : x.regs[2] = 0
    · simp [ha,hl]
      refine a.bind (m := 5) fun _ hy => ?_
      have b := munmap_len hy
      rw [ite_eq_left hl] at b
      exact b.bind (m := 3) fun _ => munmap_invalid h
    · rw [ite_eq_left ha,ite_eq_right hl,ite_eq_left ⟨ha,hl⟩]
      refine a.bind (m := 4) fun _ hy => ?_
      have b := munmap_len hy
      rw [ite_eq_right hl] at b
      exact b.bind (m := 2) fun _ => munmap_tail h
  · rw [ite_eq_right ha] at a
    simp [ha]
    exact a.bind (m := 3) fun _ => munmap_invalid h

theorem munmap_dispatch (pc : x.pc = 0x201340) (arg : x.regs[7] = entryAddr i)
    (sp : x.regs[4] = 0x123ff18) (ret : memLoad x.ram 0x123ff18 64 = 0x200cae) :
    Cert (if x.regs[6].toNat % 4096 = 0 then (if x.regs[2] = 0 then 10 else 9) else 8)
      x (WrapperPost i x) := by
  have h := dispatch_header sp ret
  apply (munmap_entry pc h).weaken
  intro y hy
  by_cases valid : x.regs[6].toNat % 4096 = 0 ∧ x.regs[2] ≠ 0
  · rw [ite_eq_left valid] at hy
    refine ⟨hy.regs,?_,(hy.regs 7 (by decide) (by decide)).trans arg,?_⟩
    · rw [hy.ram]; exact h.frame
    · rw [ite_eq_left valid]
      refine ⟨hy.pc,hy.sp,?_⟩
      rw [hy.ram]
      exact h.readback
  · rw [ite_eq_right valid] at hy
    refine ⟨hy.regs,hy.frame,(hy.regs 7 (by decide) (by decide)).trans arg,?_⟩
    rw [ite_eq_right valid]
    exact ⟨hy.pc,hy.sp,hy.result⟩

end UserAlloc

theorem UserAlloc.user_huge_bytes {i : Fin 16} {s ret : Addr} {x : View}
    (h : Direct.UserAlloc.HugeCaller i s ret x) (hi : s.toNat + 8 ≤ 0x1240000) :
    Cert 17 x (Direct.UserAlloc.HugeReturned i s ret x) :=
  (UserAlloc.huge_capacity h hi).bind (m := 3) fun _ => UserAlloc.huge_return h.toHeader
slot_rule UserAlloc.Unmap.room
slot_rule UserAlloc.Unmap.high
slot_rule UserAlloc.Unmap.upper
slot_rule UserAlloc.Unmap.extent

end Kernel.Proofs.Direct.SlotModel
