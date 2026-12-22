import Kernel.Proofs.LoaderBoundaryLogRules
import Kernel.Proofs.JournalBlocks
import Kernel.Proofs.UserMapRunUnmap

namespace Kernel.Proofs.Direct.UserMap.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees SlotMap
open Direct.NicExec (GuardCert SafeJournal)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {bp ret : Addr} {x y z : View} {i : Nat}

theorem leafLog (s : Fin 16) (hi : i < 32768) :
    SafeJournal (Write.store (table s 3 + BitVec.ofNat 64 (8*i)) 0#64).journal := by
  have lo := (SlotInit.bounds s 3 (by decide)).1
  have up := (leaves_workspace s).1
  have pos := addr_sum (table s 3) (8*i) (by omega)
  exact LoaderBoundary.LogCert.afterFlag (by omega) (by omega)

theorem cycle (hi : i < 32768) (h : Clearing s x i y) : GuardCert 4 y (Clearing s x (i+1)) := by
  have pc : y.pc = 0x205670 := h.pc.trans (by simp [next,Nat.ne_of_lt hi])
  have safe := leaves_workspace s
  have bounds := safe.1
  have write : Inside Workspace (table s 3 + BitVec.ofNat 64 (8*i)) 8 := safe.sub _ _ (by omega)
  apply GuardCert.atPc pc
  refine .issue ip205670 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_normalize
  · simp only [h.ptr,h.index,scaled]; exact write
  · simp only [h.ptr,h.index,scaled]; exact leafLog s hi
  journal_reg_step ip205678 with [h.index,bump_next]
  journal_reg_step ip20567b with [h.index,bump_next]
  journal_direct_jcc ip205682 to 0x205670 else 0x205684
  apply GuardCert.done
  simp only [h.ptr,scaled]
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

theorem clear (s : Fin 16) (pc : x.pc = 0x205670) (ptr : x.regs[1] = table s 3)
    (index : x.regs[2] = 0) : GuardCert (4*32768) x (Cleared s x) :=
  GuardCert.iterate (Clearing s x) (fun lt => cycle lt) (i := 0) 32768 rfl
    ⟨pc,ptr,index,KeepsRegs.refl _ _,fun _ h => by omega,Frame.refl _⟩

macro "cold_unmap_enter " "[" args:term,* "]" : tactic => `(tactic|
  (journal_direct_step ip205621 with []
   journal_direct_step ip205624 with []
   journal_direct_step ip205629 with []
   journal_reg_step ip20562c with [$args,*]
   journal_reg_step ip20562f with [$args,*]
   journal_reg_step ip205633 with [$args,*]
   journal_reg_step ip20563d with [$args,*]
   journal_reg_step ip205641 with [$args,*]
   journal_read_step ip205643 with [$args,*]
   · direct_guard [$args,*]
   journal_reg_step ip20564b with [$args,*]
   journal_direct_step ip205652 with []
   journal_reg_step ip205655 with [$args,*]
   journal_reg_step ip205659 with [$args,*]
   journal_reg_step ip205663 with [$args,*]
   journal_reg_step ip205666 with [$args,*]
   journal_reg_step ip205669 with [$args,*]
   journal_direct_step ip20566d with []
   journal_reg_step ip20566f with [$args,*]))

theorem unmap_entry (h : UnmapEntry s bp x) : GuardCert 19 x (UnmapEntered s bp x) := by
  have save : x.regs[4]-8#64 = bp := by rw [h.sp]; exact BitVec.add_sub_cancel _ _
  have stack : Inside Workspace bp 8 := by
    simpa using h.stack.sub 0 8 (by decide)
  have input := SlotInit.slot_input s
  have mov := SlotInit.move_low (k := s.val) (by omega)
  have low := SlotInit.high s (p := 3) (by decide)
  simp [table] at low
  apply GuardCert.atPc h.pc
  refine .issue ip205620 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_normalize
  · rw [save]; exact stack
  · rw [save]
    have := h.lo
    have := h.hi
    exact LoaderBoundary.LogCert.afterFlag (by omega) (by omega)
  cold_unmap_enter [save,h.proc,sub64,sub_value,sar64,sar_value,imul64,imul_value,
    proc_slot64,mov,SlotInit.slot_add,h.load,low,SlotInit.test_z]
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · simp
  · simp [table]
  · simp
  · simp
  · intro j hj ne
    simp at ne
    simp (disch := omega)
  · rfl

theorem unmap_to_count (h : UnmapEntry s bp x) :
    GuardCert (19 + 4*32768) x (fun z => ∃ y, UnmapEntered s bp x y ∧ Cleared s y z) :=
  (unmap_entry h).bind fun y e =>
    (clear s e.pc e.ptr e.index).weaken fun _ c => ⟨y,e,c⟩

theorem reset (h : UnmapEntry s bp x) (e : UnmapEntered s bp x y) (c : Cleared s y z) :
    GuardCert 1 z (Reset s bp x) := by
  have arg : z.regs[7] = Transport.proc KernelLinkMap.pinned s :=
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
  apply GuardCert.atPc pc
  refine .issue ip205684 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_normalize
  · rw [arg]; exact count_workspace s
  · rw [arg]
    change SafeJournal (Write.store (countAddr s) 0#64).journal
    exact LoaderBoundary.LogCert.beforeMac (by omega)
  apply GuardCert.done
  simp only [arg]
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

theorem unmap_reset (h : UnmapEntry s bp x) : GuardCert 131092 x (Reset s bp x) :=
  (unmap_to_count h).bind (m := 1) fun _ ⟨_,e,c⟩ => reset h e c

theorem choose_exit (h : UnmapCaller s bp ret x) (c : Reset s bp x y) :
    GuardCert 2 y (ExitAt s bp x) := by
  have old : memLoad y.ram 0x20d1f0#64 32 = memLoad x.ram 0x20d1f0 32 :=
    c.frame.load h.cur
  apply GuardCert.atPc c.pc
  refine GuardCert.issue ip20568f rfl ?_ (fun _ => .nil) fun _ => ?_
  · exact current_input
  · change GuardCert 1 ⟨0x205695,y.regs,(cmpSpec (memLoad y.ram 0x20d1f0#64 32)
        (y.regs[0].setWidth 32)).store y.flags,y.ram⟩ _
    journal_direct_jcc ip205695 to 0x2056a4 else 0x205697
    apply GuardCert.done
    refine ⟨?_,c.sp,c.regs,c.saved,c.count,c.installed h.head,c.frame⟩
    have nb (a b : BitVec 32) : condHolds 5#4 (cmpSpec a b) = !(a == b) := neq_branch a b
    simp only [old,c.slot,nb,current]
    have flip (b : Bool) : (if !b then 0x2056a4#64 else 0x205697#64) =
        (if b then 0x205697 else 0x2056a4) := by cases b <;> rfl
    exact flip _

theorem unmap_to_exit (h : UnmapCaller s bp ret x) : GuardCert 131094 x (ExitAt s bp x) :=
  (unmap_reset h.toUnmapEntry).bind (m := 2) fun _ c => choose_exit h c

theorem inactive (h : UnmapCaller s bp ret x) (e : ExitAt s bp x y)
    (other : ¬ current x.ram s = true) : GuardCert 2 y (Unmapped s bp ret x) := by
  have pc := e.pc.trans (ite_eq_right other)
  have sp := e.sp
  have old := e.saved.read
  have get := e.fetch h
  apply GuardCert.atPc pc
  journal_direct_step ip2056a4 with []
  · rw [sp]; exact h.saved
  refine GuardCert.retTo ip2056a5 ret h.target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp] using h.returnWord
  · simpa [View.sp,View.reg,sp] using get
  apply GuardCert.done
  refine ⟨(ite_eq_right other).symm,?_,?_,fun eq => (other eq).elim,get,e.count,e.installed,e.frame⟩
  · simp [View.put,View.sp,View.reg,sp,other,BitVec.add_assoc]
  · intro j hj free
    by_cases bp' : j = 5
    · subst j
      simp [View.put,sp,old]
    · simp at free
      simp (disch := omega) [View.put]
      exact e.regs j hj (by simp; omega)

theorem user_unmap_boot (h : UnmapCaller s bp ret x) (other : ¬ current x.ram s = true) :
    GuardCert 131096 x (Unmapped s bp ret x) :=
  (unmap_to_exit h).bind (m := 2) fun _ exit => inactive h exit other

end Kernel.Proofs.Direct.UserMap.Cold
