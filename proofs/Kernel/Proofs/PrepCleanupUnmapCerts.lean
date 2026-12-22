import Kernel.Proofs.UserMapRunSlotUnmap
import Kernel.Proofs.RegistryPCJournalRule

namespace Kernel.Proofs.Registry.PC.Journal
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open Direct Direct.UserMap Direct.SlotMap
open Direct.LoaderBoundary (AvoidCert Avoids)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem aboveFlag {a : Addr} {n : Nat} {v : BitVec n} (lo : 0x62a9dc ≤ a.toNat)
    (hi : a.toNat + n/8 ≤ 2^64) : Avoids kept (Write.store a v).journal := by
  refine .store (.store ?_ ?_) ?_ hi
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · intro p hp hit
    unfold Window at hp
    rcases hit with role | files
    · have := role_below role
      omega
    · have := file_bounds files
      omega

theorem leafAvoid (s : Fin 16) {i : Nat} (hi : i < 32768) :
    Avoids kept (Write.store (table s 3 + BitVec.ofNat 64 (8*i)) 0#64).journal := by
  have lo := (SlotInit.bounds s 3 (by decide)).1
  have up := (SlotModel.UserMap.leaves_workspace s).1
  have pos := addr_sum (table s 3) (8*i) (by omega)
  exact aboveFlag (by omega) (by omega)

theorem countAvoid (s : Fin 16) : Avoids kept (Write.store (countAddr s) 0#64).journal := by
  have lo := count_nat s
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

theorem Checked.SlotModel.UserMap.cycle {s : Fin 16} {x y : View} {i : Nat} (hi : i < 32768)
    (h : Clearing s x i y) : Journal.Cert 4 y (Clearing s x (i+1)) := by
  have pc : y.pc = 0x205670 := h.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have safe := SlotModel.UserMap.leaves_workspace s
  have bounds := safe.1
  have write : Inside SlotModel.Workspace (table s 3 + BitVec.ofNat 64 (8*i)) 8 :=
    safe.sub _ _ (by omega)
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205670 rfl Mx.unchanged) with [h.ptr,h.index,scaled]
  · exact write
  · exact leafAvoid s hi
  slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205678 rfl Mx.unchanged) with [h.index,bump_next]
  slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip20567b rfl Mx.unchanged) with [h.index,bump_next]
  refine AvoidCert.jcc (Mx.mark _ _ SlotModel.UserMap.ip205682 rfl Mx.unchanged) 0x205670 0x205684
    (by decide +kernel) (by decide) (by decide) rfl ?_
  all_goals try direct_normalize
  apply AvoidCert.done
  try simp only [h.ptr,scaled]
  have addr : (ZeroPage.offset (table s 3) i).toNat = (table s 3).toNat + 8*i :=
    addr_sum _ _ (by omega)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact bump_branch (limit := 32768) (i+1) hi (by decide) 0x205670 0x205684
  · simp [h.ptr]
  · simp
  · intro j hj ne
    have hj' : 2 ≠ j := fun eq => ne (by simp [eq])
    simp [hj']
    exact h.regs j hj ne
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact WordAt.write _ _ _
    · have old : (ZeroPage.offset (table s 3) j).toNat = (table s 3).toNat + 8*j :=
        addr_sum _ _ (by omega)
      exact (h.filled j lt).past (ZeroPage.offset (table s 3) i) 0 (by unfold Separate; omega)
  · exact Frame.afterWrite _ (ZeroPage.offset (table s 3) i) 0#64 h.outside (by omega)
      fun _ out lo up => out (by unfold leaves Window; omega)

theorem Checked.SlotModel.UserMap.clear {x : View} (s : Fin 16) (pc : x.pc = 0x205670)
    (ptr : x.regs[1] = table s 3) (index : x.regs[2] = 0) :
    Journal.Cert (4*32768) x (Cleared s x) :=
  AvoidCert.iterate (Clearing s x) (fun lt => Checked.SlotModel.UserMap.cycle lt) (i := 0) 32768 rfl
    ⟨pc,ptr,index,KeepsRegs.refl _ _,fun _ h => by omega,Frame.refl _⟩

theorem Checked.SlotModel.UserMap.unmap_entry {s : Fin 16} {bp : Addr} {x : View}
    (h : UnmapEntry s bp x) : Journal.Cert 19 x (UnmapEntered s bp x) := by
  have save : x.regs[4]-8#64 = bp := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have stack : Inside SlotModel.Workspace bp 8 := by
    simpa using (SlotModel.UserMap.UnmapEntry.stack h).sub 0 8 (by decide)
  have input := SlotInit.slot_input s
  have mov := SlotInit.move_low (k := s.val) (by omega)
  have low := SlotInit.high s (p := 3) (by decide)
  simp [table] at low
  apply AvoidCert.atPc h.pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205620 rfl Mx.unchanged) with [save]
  · exact stack
  · have := h.lo
    have := h.hi
    exact above (by omega) (by omega)
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205621 rfl Mx.unchanged) with []
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205624 rfl Mx.unchanged) with []
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205629 rfl Mx.unchanged) with []
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip20562c rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip20562f rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205633 rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip20563d rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205641 rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205643 rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals try direct_guard [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,
    proc_slot64,mov,SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip20564b rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205652 rfl Mx.unchanged) with []
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205655 rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205659 rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205663 rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205666 rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205669 rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip20566d rfl Mx.unchanged) with []
  all_goals slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip20566f rfl Mx.unchanged)
    with [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,proc_slot64,mov,
      SlotInit.slot_add,h.load,low,SlotInit.test_z]
  all_goals apply AvoidCert.done
  all_goals refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp [table]
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)
  · rfl

theorem Checked.SlotModel.UserMap.reset {s : Fin 16} {bp : Addr} {x y z : View}
    (h : UnmapEntry s bp x) (e : UnmapEntered s bp x y) (c : Cleared s y z) :
    Journal.Cert 1 z (Reset s bp x) := by
  have arg : z.regs[7] = Kernel.Spec.Guarantees.Transport.proc KernelLinkMap.pinned s :=
    (c.regs 7 (by decide) (by decide)).trans ((e.regs 7 (by decide) (by decide)).trans h.proc)
  have pc : z.pc = 0x205684 := c.pc
  have keep : KeepsRegs [0,1,2,4,5,6,8] x.regs z.regs :=
    e.regs.trans (c.regs.mono (by simp))
  have stack := h.hi
  have lower := h.lo
  have leaf := (SlotInit.bounds s 3 (by decide)).1
  have cnt := count_nat s
  have tables := (BootPT.slot_bounds s).1
  have saved : WordAt z.ram bp x.regs[5] := by
    have word : WordAt y.ram bp x.regs[5] := by rw [e.saved]; exact WordAt.write _ _ _
    refine word.frame c.outside fun k hk => ?_
    unfold leaves Window
    rw [addr_sum _ _ (by omega)]
    omega
  apply AvoidCert.atPc pc
  slot_avoid_step (Mx.mark _ _ SlotModel.UserMap.ip205684 rfl Mx.unchanged) with [arg]
  · first
    | exact SlotModel.UserMap.count_workspace s
    | (change Inside SlotModel.Workspace (countAddr s) 8; exact SlotModel.UserMap.count_workspace s)
  · first
    | exact countAvoid s
    | (change Avoids kept (Write.store (countAddr s) 0#64).journal; exact countAvoid s)
  apply AvoidCert.done
  try simp only [arg]
  refine ⟨rfl,(c.regs 0 (by decide) (by decide)).trans e.slot,
    (c.regs 4 (by decide) (by decide)).trans e.sp,keep,
    saved.past (countAddr s) 0 (by unfold Separate; omega),WordAt.write _ _ _,?_,?_⟩
  · intro head
    have f : Head s y.ram := by
      intro p hp j
      rw [e.saved]
      apply (head p hp j).past
      have pos := cell_geometry s (show p < 67 by omega) j
      unfold Separate
      omega
    apply (c.installed f).frame
    refine Frame.afterWrite _ (countAddr s) 0#64 (Frame.refl _) (by omega) ?_
    intro p hp lo hi
    unfold SlotInit.pages Window at hp
    omega
  · refine Frame.afterWrite _ (countAddr s) 0#64 ?_ (by omega) (fun _ hp lo hi => hp.2.2 ⟨lo,hi⟩)
    refine Frame.trans ?_ (c.outside.mono fun _ hp => hp.2.1)
    rw [e.saved]
    exact Frame.afterWrite _ bp x.regs[5] (Frame.refl _) (by omega) fun _ hp lo hi => hp.1 ⟨lo,hi⟩

registry_journal SlotModel.UserMap.unmap_to_exit
registry_journal SlotModel.UserMap.active
registry_journal SlotModel.UserMap.user_unmap_all

end Kernel.Proofs.Registry.PC.Journal
