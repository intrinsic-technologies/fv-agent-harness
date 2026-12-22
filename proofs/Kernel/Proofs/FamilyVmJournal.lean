import Kernel.Proofs.PrepCleanupUnmapCerts
import Kernel.Proofs.FamilyVmReject
import Kernel.Proofs.UserAllocRunOrigin
import Kernel.Proofs.UserMapRunReload
import Kernel.Proofs.UserMapRunFlush
import Kernel.Proofs.UserMapRunReloadPlan
import Kernel.Proofs.UserAllocRunResume

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct
open Direct.UserAlloc (Header Checked aligned_iff HugeCaller Clamped and64Imm32 and_value pageUp hugeUp)
open Direct.UserMap (sub64 sub_value imul32Imm32 imul_value proc_slot32)
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false
set_option linter.unusedSimpArgs false

theorem Checked.SlotModel.UserAlloc.munmap_align {ret : Addr} {x : View}
    (pc : x.pc = 0x201340) (h : Header 0x123ff10 ret x) :
    Journal.Cert 5 x (Checked 0x123ff10 x
      (if x.regs[6].toNat % 4096 = 0 then 0x20134d else 0x201358)) := by
  have top : x.regs[4] = 0x123ff18#64 := h.sp
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201340 rfl Mx.unchanged) with [top]
  · refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact .inr (.inl ⟨by omega,by omega⟩)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201341 rfl Mx.unchanged) with [top]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201344 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip201347 rfl Mx.unchanged) with []
  · first | exact True.intro | (direct_wide; done)
  all_goals try direct_wide
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20134b rfl Mx.unchanged)
    0x201358 0x20134d (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,rfl,?_⟩
  · by_cases ha : x.regs[6].toNat % 4096 = 0
    · simp [shiftCount,SlotModel.UserAlloc.Vm.shlZero,(aligned_iff _).mpr ha,ha]
    · simp [shiftCount,SlotModel.UserAlloc.Vm.shlZero,ha]
      exact mt (aligned_iff _).mp ha
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

registry_journal SlotModel.UserAlloc.munmap_dispatch

theorem Checked.SlotModel.UserAlloc.huge_capacity {s ret : Addr} {x : View} {i : Fin 16}
    (h : HugeCaller i s ret x) (hi : s.toNat + 8 ≤ 0x1240000) :
    Journal.Cert 14 x (Clamped i s x) := by
  have off : x.regs[4] - 8#64 = s := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have low := h.lowerStack
  have new : Inside SlotModel.Workspace s 8 :=
    ⟨by omega,by omega,fun _ l u => .inr (.inl ⟨by omega,by omega⟩)⟩
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207830 rfl Mx.unchanged) with [off]
  · exact new
  · exact above (by omega) (by omega)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207831 rfl Mx.unchanged) with [off]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207834 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207839 rfl Mx.unchanged)
    with [h.proc,sub64,sub_value]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20783c rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207840 rfl Mx.unchanged)
    with [imul32Imm32,imul_value,proc_slot32]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207846 rfl Mx.unchanged)
    with [UserImage.size_address,h.read]
  · exact UserImage.size_input i
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20784e rfl Mx.unchanged) with [h.read]
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip207855 rfl Mx.unchanged)
    0x20785b 0x207857 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  simp only [UserImage.slot_nonempty,↓reduceIte]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20785b rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207862 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207866 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20786d rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207872 rfl Mx.unchanged) with []
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,rfl⟩
  · simp
    exact UserImage.clamp i
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

registry_journal SlotModel.UserAlloc.user_huge_bytes

section
open Direct.UserAlloc.Unmap (Entered next_pc fits window_test Call call_frame stack Query Limit
  layout_call called WithVa edge)
open SlotModel.UserAlloc (stack8)
variable {x y : View} {i : Fin 16}

theorem Checked.SlotModel.UserAlloc.Unmap.enter (pc : x.pc = 0x20ba90) (sp : x.regs[4] = 0x123ff18) :
    Journal.Cert 10 x (Entered x (if x.regs[6] >>> 26 = 0x40#64 then 0x20baa7 else 0x20bace)) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba90 rfl Mx.unchanged) with [sp]
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba91 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba94 rfl Mx.unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba96 rfl Mx.unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba98 rfl Mx.unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba99 rfl Mx.unchanged) with []
  · exact stack8 (by decide) (by decide)
  · exact above (by decide) (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba9a rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20ba9d rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20baa1 rfl Mx.unchanged) with []
  apply AvoidCert.jcc (Mx.mark _ _ SlotModel.UserAlloc.ip20baa5 rfl Mx.unchanged)
    0x20bace 0x20baa7 (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  direct_normalize
  apply AvoidCert.done
  refine ⟨?_,?_,?_,?_,rfl⟩
  · simp [next_pc]
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem Checked.SlotModel.UserAlloc.Unmap.small_call (en : Entered x 0x20bab9 y) :
    Journal.Cert 3 y (Call x 0x205520 0x20bacc (pageUp x.regs[2])) := by
  have len := en.regs 2 (by decide) (by decide)
  apply AvoidCert.atPc en.pc_eq
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20bab9 rfl Mx.unchanged) with [len]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20bac0 rfl Mx.unchanged)
    with [and64Imm32,and_value,len]
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20bac7 rfl Mx.unchanged)
    0x205520 0x20bacc (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · rw [en.sp]; exact stack8 (by decide) (by decide)
  · rw [en.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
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

theorem Checked.SlotModel.UserAlloc.Unmap.query (en : Entered x 0x20bace y)
    (proc : x.regs[7] = Direct.ProcessRun.entryAddr i)
    (layout : Direct.UserMap.LayoutWords x.ram) : Journal.Cert 4 y (Query i x) := by
  have arg := en.regs 7 (by decide) (by decide)
  apply AvoidCert.atPc en.pc_eq
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20bace rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20bad1 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20bad4 rfl Mx.unchanged) with []
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20bad7 rfl Mx.unchanged)
    0x207830 0x20badc (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · rw [en.sp]; exact stack8 (by decide) (by decide)
  · rw [en.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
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

theorem Checked.SlotModel.UserAlloc.Unmap.huge_call (g : WithVa x 0x20bb16 (edge i - x.regs[6]) y) :
    Journal.Cert 5 y (Call x 0x207a70 0x20bb2f (hugeUp x.regs[2])) := by
  obtain ⟨h,va⟩ := g
  apply AvoidCert.atPc h.pc_eq
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20bb16 rfl Mx.unchanged) with []
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20bb19 rfl Mx.unchanged) with [h.len]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20bb20 rfl Mx.unchanged)
    with [and64Imm32,and_value]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip20bb27 rfl Mx.unchanged) with []
  apply AvoidCert.call (Mx.mark _ _ SlotModel.UserAlloc.ip20bb2a rfl Mx.unchanged)
    0x207a70 0x20bb2f (by decide +kernel) rfl (by decide)
  · first | rfl | simp
  all_goals try direct_normalize
  · rw [h.sp]; exact stack8 (by decide) (by decide)
  · rw [h.sp]; exact above (by decide) (by decide)
  apply AvoidCert.done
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
end

registry_journal SlotModel.UserAlloc.Unmap.select
registry_journal SlotModel.UserAlloc.Unmap.limit
registry_journal SlotModel.UserAlloc.Unmap.chooseHigh
registry_journal SlotModel.UserAlloc.Unmap.choose

theorem cellAvoid (s : Fin 16) {p : Nat} (hp : p < 67) (j : Fin 512) {n : Nat} {v : BitVec n}
    (hn : n ≤ 64) : Avoids kept (Write.store (SlotMap.cell s p j) v).journal := by
  have g := SlotMap.cell_geometry s hp j
  have b := (BootPT.slot_bounds s).1
  exact aboveFlag (by omega) (by omega)

theorem countAvoidAny (s : Fin 16) (v : Addr) :
    Avoids kept (Write.store (Direct.UserMap.countAddr s) v).journal := by
  have lo := Direct.UserMap.count_nat s
  refine .store (.store ?_ ?_) ?_ (by omega)
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · rintro p hp (⟨j,h⟩ | ⟨j,h⟩ | h)
    · unfold Window at hp h
      by_cases eq : s.val = j.val <;> omega
    · unfold Window at hp h
      by_cases eq : s.val = j.val <;> omega
    · unfold Window at hp
      omega

section
open SlotModel.UserAlloc (Room Saved saved4K saved2M)
variable {st : Addr} {x : View}

theorem Checked.SlotModel.UserAlloc.save4K (ip : x.pc = 0x205520) (room : Room st)
    (sp : x.regs[4] = st+16#64) :
    Journal.Cert 3 x (Saved 0x205525 st [4,5] (saved4K st x) x) := by
  have push := show x.regs[4]-8#64 = st+8#64 by rw [sp,SlotModel.UserAlloc.Room.sp]
  have bx : st+8#64-8#64 = st := BitVec.add_sub_cancel _ _
  have addr := room.addr
  have lo := room.lo
  have hi := room.hi
  apply AvoidCert.atPc ip
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip205520 rfl Mx.unchanged) with [push]
  · exact room.stack.sub 8 8 (by decide)
  · exact above (by omega) (by omega)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip205521 rfl Mx.unchanged) with [push]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip205524 rfl Mx.unchanged) with [bx]
  · simpa using room.stack.sub 0 8 (by decide)
  · exact above (by omega) (by omega)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)

theorem Checked.SlotModel.UserAlloc.save2M (ip : x.pc = 0x207b21) (room : Room st)
    (sp : x.regs[4] = st+16#64) :
    Journal.Cert 4 x (fun y => Saved 0x207b4b (st+8#64) [4,5,8] (saved2M st x) x y ∧
      y.regs[8] = 0xfffffffe00000000) := by
  have push := show x.regs[4]-8#64 = st+8#64 by rw [sp,SlotModel.UserAlloc.Room.sp]
  have addr := room.addr
  have lo := room.lo
  have hi := room.hi
  apply AvoidCert.atPc ip
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207b21 rfl Mx.unchanged) with [push]
  · exact room.stack.sub 8 8 (by decide)
  · exact above (by omega) (by omega)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207b22 rfl Mx.unchanged) with [push]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207b25 rfl Mx.unchanged) with []
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip207b2f rfl Mx.unchanged)
    0x207b4b (by decide +kernel) (by decide)
  · first | rfl | simp
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,rfl⟩,?_⟩
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)
  · simp
end

section
open SlotModel.UserAlloc (WritePost remove4K remove2M dec_value leaf_workspace counter_workspace
  cleared decMem64 addMem64)
variable {s : Fin 16} {x : View} {d : Nat} {j : Fin 512}

theorem Checked.SlotModel.UserAlloc.clear4K (pc : x.pc = 0x2055da)
    (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (hd : d < 32) (dest : x.regs[10] + ((x.regs[9] >>> 12) <<< 3) = SlotMap.cell s (3+d) j) :
    Journal.Cert 4 x (WritePost s (3+d) j 0 remove4K 9 0x205590 x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2055da rfl Mx.unchanged) with [dest]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2055de rfl Mx.unchanged) with [dest]
  · exact leaf_workspace s (by omega) (by omega) j
  · exact cellAvoid s (by omega) j (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip2055e6 rfl Mx.unchanged)
    with [decMem64,Direct.UserAlloc.decMem64,dec_value,arg]
  · exact counter_workspace s
  · exact countAvoidAny s _
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip2055ed rfl Mx.unchanged)
    0x205590 (by decide +kernel) (by decide)
  · first | rfl | simp
  apply AvoidCert.done
  refine ⟨rfl,?_,?_⟩
  · intro k hk ne
    simp at ne
    simp [Ne.symm ne]
  · exact cleared s (by omega) (by omega) j remove4K _

theorem Checked.SlotModel.UserAlloc.clear2M (pc : x.pc = 0x207b5d)
    (arg : x.regs[7] = Transport.proc KernelLinkMap.pinned s)
    (hd : d < 32) (dest : x.regs[2] + ((x.regs[9] >>> 21) <<< 3) = SlotMap.cell s (35+d) j) :
    Journal.Cert 4 x (WritePost s (35+d) j 0 remove2M 9 0x207b40 x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207b5d rfl Mx.unchanged) with [dest]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207b61 rfl Mx.unchanged) with [dest]
  · exact leaf_workspace s (by omega) (by omega) j
  · exact cellAvoid s (by omega) j (by decide)
  slot_avoid_step (Mx.mark _ _ SlotModel.UserAlloc.ip207b69 rfl Mx.unchanged)
    with [addMem64,Direct.UserAlloc.addMem64,arg]
  · exact counter_workspace s
  · exact countAvoidAny s _
  apply AvoidCert.jump (Mx.mark _ _ SlotModel.UserAlloc.ip207b74 rfl Mx.unchanged)
    0x207b40 (by decide +kernel) (by decide)
  · first | rfl | simp
  apply AvoidCert.done
  refine ⟨rfl,?_,?_⟩
  · intro k hk ne
    simp at ne
    simp [Ne.symm ne]
  · exact cleared s (by omega) (by omega) j remove2M _
end

registry_journal SlotModel.UserAlloc.Unmap.rejected
registry_journal SlotModel.UserAlloc.Unmap.endSmall
registry_journal SlotModel.UserAlloc.Unmap.endHuge
registry_journal SlotModel.UserAlloc.munmap4K
registry_journal SlotModel.UserAlloc.munmap2M

end Kernel.Proofs.Registry.PC.Journal
