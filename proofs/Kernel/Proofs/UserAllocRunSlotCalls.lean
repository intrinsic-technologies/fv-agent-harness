import Kernel.Proofs.UserAllocRunSlotEntry
import Kernel.Proofs.UserAllocRunSlotCount

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserAlloc (and64Imm32 and_value pageUp hugeUp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem stack8 {p : Addr} (lo : 0x1220000 ≤ p.toNat) (hi : p.toNat + 8 ≤ 0x1240000) :
    Inside Workspace p 8 :=
  ⟨by omega,by omega,fun _ a b => .inr (.inl ⟨by omega,by omega⟩)⟩

namespace Unmap
open Kernel.Proofs.Direct.UserAlloc.Unmap (Entered next_pc fits window_test Call call_frame stack Query Limit
  layout_call called WithVa edge)

variable {x y : View} {i : Fin 16}

theorem enter (pc : x.pc = 0x20ba90) (sp : x.regs[4] = 0x123ff18) :
    Cert 10 x (Entered x (if x.regs[6] >>> 26 = 0x40#64 then 0x20baa7 else 0x20bace)) := by
  apply Cert.atPc pc
  slot_step ip20ba90 with [sp]
  · exact stack8 (by decide) (by decide)
  slot_step ip20ba91 with []
  slot_step ip20ba94 with []
  · exact stack8 (by decide) (by decide)
  slot_step ip20ba96 with []
  · exact stack8 (by decide) (by decide)
  slot_step ip20ba98 with []
  · exact stack8 (by decide) (by decide)
  slot_step ip20ba99 with []
  · exact stack8 (by decide) (by decide)
  slot_step ip20ba9a with []
  slot_step ip20ba9d with []
  slot_step ip20baa1 with []
  refine Cert.jcc ip20baa5 0x20bace 0x20baa7 (by decide +kernel) rfl (by decide) rfl ?_
  direct_normalize
  apply Cert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp [next_pc]
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem small_call (en : Entered x 0x20bab9 y) :
    Cert 3 y (Call x 0x205520 0x20bacc (pageUp x.regs[2])) := by
  have len := en.regs 2 (by decide) (by decide)
  apply Cert.atPc en.pc_eq
  slot_step ip20bab9 with [len]
  slot_step ip20bac0 with [and64Imm32,and_value,len]
  refine Cert.call ip20bac7 0x205520 0x20bacc (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · rw [en.sp]; exact stack8 (by decide) (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [en.sp]
  · simpa using en.bp
  · simpa using en.regs 7 (by decide) (by decide)
  · simpa using en.regs 6 (by decide) (by decide)
  · simp [pageUp]
  · simpa using en.regs 12 (by decide) (by decide)
  · simpa using en.regs 13 (by decide) (by decide)
  · simp [en.sp,word64_at]
  · simp only [en.sp]
    change Frame _ (stack x) (memStore y.ram 0x123fee8 0x20bacc#64)
    rw [en.ram]
    exact call_frame _ _

theorem query (en : Entered x 0x20bace y) (proc : x.regs[7] = Direct.ProcessRun.entryAddr i)
    (layout : Direct.UserMap.LayoutWords x.ram) : Cert 4 y (Query i x) := by
  have arg := en.regs 7 (by decide) (by decide)
  apply Cert.atPc en.pc_eq
  slot_step ip20bace with []
  slot_step ip20bad1 with []
  slot_step ip20bad4 with []
  refine Cert.call ip20bad7 0x207830 0x20badc (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · rw [en.sp]; exact stack8 (by decide) (by decide)
  apply Cert.done
  refine ⟨⟨⟨?_,by direct_bounds,by decide,?_⟩,rfl,?_,by decide,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [en.sp]
  · simp [en.sp,word64_at]
  · simp [arg,proc]
  · simpa [en.sp,en.ram,called] using (layout_call layout).size i
  · simpa using en.bp
  · simpa using arg
  · simpa using en.regs 6 (by decide) (by decide)
  · simpa using en.regs 2 (by decide) (by decide)
  · simpa using en.regs 12 (by decide) (by decide)
  · simpa using en.regs 13 (by decide) (by decide)
  · simp [en.sp,en.ram,called]

theorem limit (en : Entered x 0x20bace y) (proc : x.regs[7] = Direct.ProcessRun.entryAddr i)
    (layout : Direct.UserMap.LayoutWords x.ram) : Cert 21 y (Limit i x) := by
  refine (query en proc layout).bind (m := 17) fun z q => ?_
  apply (user_huge_bytes q.caller (by decide)).weaken
  intro w hw
  refine ⟨hw.pc,hw.sp,(hw.regs 5 (by decide) (by decide)).trans q.bp,
    (hw.regs 3 (by decide) (by decide)).trans q.proc,
    (hw.regs 15 (by decide) (by decide)).trans q.va,
    (hw.regs 14 (by decide) (by decide)).trans q.len,
    (hw.regs 12 (by decide) (by decide)).trans q.r12,
    (hw.regs 13 (by decide) (by decide)).trans q.r13,hw.bytes,?_⟩
  have prior : Frame (fun p => ¬ Window 0x123fee0 16 p) (stack x) z.ram := by
    rw [q.ram,called]
    exact call_frame _ _
  apply prior.trans
  apply hw.frame.mono
  intro p hp hit
  change Window 0x123fee0 8 p at hit
  apply hp
  unfold Window at hit ⊢
  omega

theorem huge_call (g : WithVa x 0x20bb16 (edge i - x.regs[6]) y) :
    Cert 5 y (Call x 0x207a70 0x20bb2f (hugeUp x.regs[2])) := by
  obtain ⟨h,va⟩ := g
  apply Cert.atPc h.pc_eq
  slot_step ip20bb16 with []
  slot_step ip20bb19 with [h.len]
  slot_step ip20bb20 with [and64Imm32,and_value]
  slot_step ip20bb27 with []
  refine Cert.call ip20bb2a 0x207a70 0x20bb2f (by decide +kernel) rfl (by decide) rfl ?_ ?_
  all_goals try direct_normalize
  · rw [h.sp]; exact stack8 (by decide) (by decide)
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [h.sp]
  · simpa using h.bp
  · simpa using h.proc
  · simpa using va
  · simp [hugeUp]
  · simpa using h.r12
  · simpa using h.r13
  · simp [h.sp,word64_at]
  · simp only [h.sp]
    change Frame _ (stack x) (memStore y.ram 0x123fee8 0x20bb2f#64)
    exact h.frame.trans (call_frame _ _)

theorem select (pc : x.pc = 0x20ba90) (sp : x.regs[4] = 0x123ff18) :
    Cert (if x.regs[6] >>> 26 = 0x40#64 then 14 else 10) x
      (Entered x (if fits x.regs[6] x.regs[2] then 0x20bab9 else 0x20bace)) := by
  have en := enter pc sp
  by_cases sm : x.regs[6] >>> 26 = 0x40#64
  · rw [ite_eq_left sm] at en ⊢
    have small := (window_test _).mp sm
    simp only [fits,small,true_and]
    exact en.bind (m := 4) fun _ h => room h small
  · rw [ite_eq_right sm] at en ⊢
    have miss : ¬ fits x.regs[6] x.regs[2] := fun h => sm ((window_test _).mpr h.1)
    rw [ite_eq_right miss]
    exact en

end Unmap
end Kernel.Proofs.Direct.SlotModel.UserAlloc
