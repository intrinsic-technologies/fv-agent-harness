import Kernel.Proofs.JournalBlocks
import Kernel.Proofs.LoaderBoundaryLogRules
import Kernel.Proofs.RoleLoaderCommitCall
import Kernel.Proofs.RoleLoaderJournalCopy

namespace Kernel.Proofs.Direct.RoleLoader.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.NicExec (GuardCert SafeJournal)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {r : Role} {x y z t : View} {i : Nat}

theorem name_check {x : View} {r : Role} {i : Nat}
    (pc : x.pc = 0x207000) (src : x.regs[7] = r.argv0) (idx : x.regs[0] = bump i)
    (hi : i ≤ r.nameSize) : GuardCert 2 x (fun y =>
      y.pc = (if i = r.nameSize then 0x207011 else 0x207006) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  have addr : x.ea (.sib 7 (some 0) 0 .none) 4 = r.argv0 + bump i := by
    simp [View.ea,View.reg,Disp.value,idx,src]
  refine GuardCert.issue ip207000 pc ?_ (fun _ => .nil) fun _ => ?_
  · change Inside fixedRO (x.ea (.sib 7 (some 0) 0 .none) 4) 1
    rw [addr]
    exact r.fixed.sub i 1 (by omega)
  change GuardCert 1 ⟨x.pc+4,x.regs,(cmpSpec (fixedAt
    (x.ea (.sib 7 (some 0) 0 .none) 4)).toBitVec 0).store x.flags,x.ram⟩ _
  rw [addr,pc]
  refine GuardCert.jcc ip207004 0x207011 0x207006 (by decide) (by decide) (by decide) rfl
    (.done ⟨?_,rfl,rfl⟩)
  have eq (x : BitVec 8) : condHolds 4 (cmpSpec x 0) = (x == 0) := by
    change (x - 0#8 == 0) = _
    rw [BitVec.sub_zero]
  simp only [StatusFlags.ofRFLAGS_store,eq,r.end_byte i hi,decide_eq_true_eq]

theorem length_start (pc : x.pc = 0x206ff0) (sp : x.regs[4] = 0x123ff48)
    (src : x.regs[7] = r.argv0) (bound : x.regs[6] = 63) :
    GuardCert 6 x (NameLoop r x 0) := by
  apply GuardCert.atPc pc
  journal_direct_step ip206ff0 with [sp]
  · direct_guard [sp,bound]
  journal_direct_step ip206ff1 with []
  journal_direct_step ip206ff4 with []
  journal_reg_step ip206ff6 with [sp,bound]
  journal_direct_jcc ip206ff9 to 0x207011 else 0x206ffb
  journal_direct_step ip206ffb with []
  apply GuardCert.done
  exact ⟨rfl,by simp [bump],by simpa using bound,by simpa using src,by simp,by simp,by simp,rfl⟩

theorem length_step (s : NameLoop r x i y) (hi : i < r.nameSize) :
    GuardCert 5 y (NameLoop r x (i+1)) := by
  refine (name_check s.pc s.src s.idx (Nat.le_of_lt hi)).bind (m := 3) fun z checked => ?_
  obtain ⟨pc,regs,ram⟩ := checked
  rw [ite_eq_right (Nat.ne_of_lt hi)] at pc
  have idx : z.regs[0] = bump i := by rw [regs,s.idx]
  have bound : z.regs[6] = 63#64 := by rw [regs,s.bound]; rfl
  have less := length_branch (Nat.lt_of_lt_of_le hi r.short.2)
  apply GuardCert.atPc pc
  journal_reg_step ip207006 with [idx,bound,bump_next]
  journal_byte_step ip207009 with [idx,bound,bump_next]
  journal_direct_jcc ip20700c to 0x207000 else 0x20700e
  apply GuardCert.done
  refine ⟨?_,?_,?_,?_,?_,?_,?_,ram.trans s.mem⟩
  · simp only [less,ite_true]; rfl
  · simp
  · simp [bound]
  · simp [regs,s.src]
  · simp [regs,s.sp]
  · simp [regs,s.bx]
  · simp [regs,s.r14]

theorem length_exit (s : NameLoop r x r.nameSize y)
    (ret : memLoad x.ram 0x123ff48 64 = 0x201643) : GuardCert 4 y (Measured r x) := by
  refine (name_check s.pc s.src s.idx (Nat.le_refl _)).bind (m := 2) fun z checked => ?_
  obtain ⟨pc,regs,ram⟩ := checked
  rw [ite_eq_left rfl] at pc
  have sp : z.regs[4] = 0x123ff40#64 := by rw [regs,s.sp]; rfl
  have mem : z.ram = memStore x.ram 0x123ff40 x.regs[5] := ram.trans s.mem
  have bp : memLoad z.ram 0x123ff40#64 64 = x.regs[5] := by rw [mem]; exact word64_at _ _ _
  have fetch : memLoad z.ram 0x123ff48#64 64 = 0x201643#64 := by
    rw [mem,read_past _ _ _ _ _ (by decide)]
    exact ret
  apply GuardCert.atPc pc
  journal_direct_step ip207011 with []
  · direct_guard [sp]
  journal_direct_return ip207012 to 0x201643 with [sp,fetch]
  apply GuardCert.done
  refine ⟨rfl,?_,by simp [sp],?_,?_,?_,mem⟩
  · simp [regs,s.idx]
  · simp [sp,bp]
  · simp [regs,s.bx]
  · simp [regs,s.r14]

theorem kstrnlen (pc : x.pc = 0x206ff0) (sp : x.regs[4] = 0x123ff48)
    (src : x.regs[7] = r.argv0) (bound : x.regs[6] = 63)
    (ret : memLoad x.ram 0x123ff48 64 = 0x201643) : GuardCert (nameCost r) x (Measured r x) := by
  refine (length_start pc sp src bound).bind (m := 5*r.nameSize+4) fun y start => ?_
  have scan := GuardCert.iterate (limit := r.nameSize) (cost := 5) (NameLoop r x)
    (fun hi s => length_step s hi) r.nameSize (Nat.zero_add _) start
  exact scan.bind (m := 4) fun _ s => length_exit s ret

theorem clear_args (pc : x.pc = 0x20160e) (ok : x.regs[0] = 0) :
    GuardCert 5 x (fun y => y.pc = 0x201636 ∧ y.regs = x.regs ∧ y.ram = emptyArgs x.ram) := by
  apply GuardCert.atPc pc
  journal_reg_step ip20160e with [ok]
  journal_direct_jcc32 ip201611 to 0x2016c0 else 0x201617
  refine GuardCert.storeRip ip201617 0x210b18 0x201622 0 (by decide +kernel) (by decide) (by decide +kernel) rfl ?_ ?_ ?_
  · direct_guard []
  · direct_off_mac
  journal_reg_step ip201622 with [Form.legacyStoreImm32]
  · direct_bounds
  journal_reg_step ip20162c with [Form.legacyStoreImm32]
  · direct_bounds
  exact .done ⟨rfl,rfl,rfl⟩

theorem name_call (pc : x.pc = 0x20160e) (ok : x.regs[0] = 0)
    (sp : x.regs[4] = 0x123ff50) (namePtr : x.regs[14] = r.argv0) :
    GuardCert 8 x (NameCall r x) := by
  refine (clear_args pc ok).bind (m := 3) fun y h => ?_
  obtain ⟨ip,regs,mem⟩ := h
  have push : y.regs[4] - 8#64 = 0x123ff48#64 := by rw [regs,sp]; decide
  apply GuardCert.atPc ip
  journal_direct_step ip201636 with []
  journal_direct_step ip20163b with []
  refine GuardCert.call ip20163e 0x206ff0 0x201643 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [push]
  · have high : 0x62a9dc ≤ (y.regs[4]-8#64).toNat := by rw [push]; decide
    simpa using high
  rw [push,mem]
  apply GuardCert.done
  exact ⟨rfl,by simp,by simp [regs],by simp [regs],by simp [regs,namePtr],
    by simp,by simp [regs,namePtr],rfl⟩

theorem measure_args (pc : x.pc = 0x20160e) (ok : x.regs[0] = 0)
    (sp : x.regs[4] = 0x123ff50) (namePtr : x.regs[14] = r.argv0) :
    GuardCert (8+nameCost r) x (ArgReady r x) := by
  refine (name_call pc ok sp namePtr).bind fun y c => ?_
  have ret : memLoad y.ram 0x123ff48 64 = 0x201643 := by rw [c.mem,word64_at]; rfl
  exact (kstrnlen c.pc c.sp c.di c.si ret).weaken fun _ h => c.done h

theorem arg_capacity (pc : y.pc = 0x201643) (empty : EmptyArgs y.ram) :
    GuardCert 2 y (fun z => z.pc = 0x20164c ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  apply GuardCert.atPc pc
  refine GuardCert.issue ip201643 rfl ?_ (fun _ => .nil) fun _ => ?_
  · exact (by direct_bounds : Inside Inputs 0x210b10 4)
  change GuardCert 1 ⟨0x20164a,y.regs,(cmpSpec (memLoad y.ram 0x210b10 32) 31).store y.flags,y.ram⟩ _
  rw [empty.argc]
  journal_direct_jcc ip20164a to 0x2016b0 else 0x20164c
  exact .done ⟨rfl,rfl,rfl⟩

theorem arg_copy_call (a : ArgReady r x y) : GuardCert 12 y (ArgCopyCall r y) := by
  refine (arg_capacity a.pc a.empty).bind (m := 10) fun z h => ?_
  obtain ⟨pc,regs,ram⟩ := h
  have push : z.regs[4]-8#64 = 0x123ff48#64 := by rw [regs,a.sp]; decide
  have size : z.regs[0] = bump r.nameSize := by rw [regs,a.size]
  have used : memLoad z.ram 0x210b18#64 64 = 0#64 := by rw [ram]; exact a.empty.len
  apply GuardCert.atPc pc
  refine GuardCert.load64Rip ip20164c 0x210b18 0x201653 (by decide +kernel) (by decide) rfl ?_ ?_
  all_goals try direct_wide
  · direct_guard [used,size]
  journal_reg_step ip201653 with [used,size]
  journal_reg_step ip201657 with [used,size]
  journal_reg_step ip20165e with [used,size]
  journal_direct_jcc ip201665 to 0x2016b0 else 0x201667
  simp only [arg_limit,Bool.false_eq_true,ite_false]
  journal_reg_step ip201667 with [push]
  journal_direct_step ip20166e with []
  journal_direct_step ip201671 with []
  journal_direct_step ip201674 with []
  refine GuardCert.call ip201677 0x206e60 0x20167c (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [push]
  · have high : 0x62a9dc ≤ (z.regs[4]-8#64).toNat := by rw [push]; decide
    simpa using high
  rw [push,ram]
  apply GuardCert.done
  refine ⟨rfl,by simp,by simp,?_,?_,?_,?_,?_,rfl⟩
  · simp [regs,a.r14]
  · simp [size]
  · simp [size]
  · simp [regs]
  · simp [regs]

theorem terminate (done : ArgCopied r x y) :
    GuardCert 2 y (fun z => z.pc = 0x20168c ∧ z.regs[0] = 0 ∧
      z.regs[14] = bump r.nameSize ∧ KeepsRegs [0] y.regs z.regs ∧
      z.ram = memStore y.ram r.nameEnd 0#8) := by
  have used : memLoad y.ram 0x210b18#64 64 = 0#64 := done.empty.len
  apply GuardCert.atPc done.pc
  refine GuardCert.load64Rip ip20167c 0x210b18 0x201683 (by decide) (by decide) rfl ?_ ?_
  · direct_bounds
  refine GuardCert.issue ip201683 rfl ?_ (fun _ => ?_) fun _ => ?_
  all_goals try direct_regs [Form.storeImm8,used,done.r14]
  · exact r.nameEnd_safe
  · change SafeJournal (Write.store r.nameEnd 0#8).journal
    apply LoaderBoundary.LogCert.beforeMac
    have := r.nameEnd_nat
    have := r.short
    omega
  apply GuardCert.done
  refine ⟨rfl,by simp,by simp [done.r14],?_,rfl⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep]

theorem put_arg_table (pc : z.pc = 0x20168c) (ax : z.regs[0] = 0)
    (len : z.regs[14] = bump r.nameSize) (argc : memLoad z.ram 0x210b10 32 = 0) :
    GuardCert 7 z (fun t => t.pc = 0x2016b0 ∧ KeepsRegs [0,1] z.regs t.regs ∧
      t.ram = argTable r z.ram) := by
  have count : memLoad z.ram 0x210b10#64 32 = 0#32 := argc
  apply GuardCert.atPc pc
  journal_direct_step ip20168c with []
  · direct_bounds
  simp only [count]
  journal_wide_step ip201692 with []
  · direct_bounds
  journal_reg_step ip20169a with [ax,len]
  journal_reg_step ip20169d with [bump_next]
  refine GuardCert.store64Rip ip2016a0 0x210b18 0x2016a7 (by decide) (by decide) rfl ?_ ?_ ?_
  · direct_bounds
  · direct_off_mac
  journal_reg_step ip2016a7 with [PrepMap.lea32,leaSpec]
  journal_direct_step ip2016aa with []
  · direct_guard []
  apply GuardCert.done
  refine ⟨rfl,?_,?_⟩
  · intro j hj keep
    simp at keep
    simp (disch := omega)
  · simp [argTable]

theorem store_arg (a : ArgCopied r x y) : GuardCert 9 y (ArgStored r x) := by
  refine (terminate a).bind (m := 7) fun z h => ?_
  obtain ⟨pc,ax,len,regs,mem⟩ := h
  have f : Frame (fun p => ¬ Window (0x210b20+r.nameSize) 1 p) y.ram z.ram := by
    rw [mem]; exact name_frame _ _
  have empty : EmptyArgs z.ram := by
    refine a.empty.frame (f.mono ?_)
    intro p hp; unfold Window at hp ⊢; omega
  have full : Bytes z.ram 0x210b20 (r.nameSize+1) r.nameByte := by
    rw [mem]; exact terminated_name a.name
  apply (put_arg_table pc ax len empty.argc).weaken
  rintro t ⟨ip,rest,ram⟩
  have keep := rest
  refine ⟨ip,(keep 4 (by decide) (by decide)).trans ((regs 4 (by decide) (by decide)).trans a.sp),
    (keep 5 (by decide) (by decide)).trans ((regs 5 (by decide) (by decide)).trans a.bp),
    (keep 3 (by decide) (by decide)).trans ((regs 3 (by decide) (by decide)).trans a.bx),?_,?_⟩
  · rw [ram]; exact boot_args r empty.envc full
  · rw [ram]
    refine (a.frame.mono (fun _ hp => hp.1)).trans
      ((f.mono ?_).trans ((argTable_frame _ _).mono ?_))
    all_goals
      intro p hp
      have := r.short
      unfold ExecKeep ArgCopyKeep Window at hp
      try unfold TableKeep
      unfold Window
      omega

theorem invoke_commit (a : ArgStored r x y) (bp : x.regs[5] = 0x123ff90)
    (bx : x.regs[3] = proc r.slot) : GuardCert 4 y (CommitCall r x) := by
  have push : y.regs[4]-8#64 = 0x123ff48#64 := by rw [a.sp]; decide
  have fp := a.bp.trans bp
  apply GuardCert.atPc a.pc
  journal_reg_step ip2016b0 with [push,fp]
  journal_reg_step ip2016b4 with [push,fp]
  journal_direct_step ip2016b8 with []
  refine GuardCert.call ip2016bb 0x2016d0 0x2016c0 (by decide +kernel) (by decide) (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [push,fp]
  · have high : 0x62a9dc ≤ (y.regs[4]-8#64).toNat := by rw [push]; decide
    simpa using high
  rw [push]
  apply GuardCert.done
  refine ⟨rfl,by simp,by simp [fp],by simp [a.bx,bx],by simp,by simp,
    word64_at _ _ _,a.args.returnWord,?_⟩
  refine Frame.afterWrite _ _ _ a.frame (by decide) ?_
  intro p hp lo hi
  have out := hp.1.2
  unfold Window at out
  simp only [BitVec.reduceToNat] at lo hi
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem copy_arg (a : ArgReady r x y) (code : Immutable x.ram) :
    GuardCert (12+PrepCopy.Bus.cost r.nameSize) y (ArgCopied r x) := by
  refine (arg_copy_call a).bind fun z c => ?_
  have rom : Immutable z.ram := by
    refine code.frame ((a.frame.mono ?_).trans (c.frame.mono ?_))
    all_goals
      intro p hp; unfold imm inRO inText at hp
      try unfold ArgKeep
      unfold Window; omega
  have off : ColdGuard.OffMac 0x210b20 r.nameSize := by
    have := r.short
    constructor <;> unfold Separate <;> simp only [BitVec.reduceToNat] <;> omega
  exact (Journal.memcpy c.caller (by decide) off).weaken fun _ done => c.finish a rom done

theorem commit_call (pc : x.pc = 0x20160e) (ok : x.regs[0] = 0)
    (sp : x.regs[4] = 0x123ff50) (bp : x.regs[5] = 0x123ff90)
    (bx : x.regs[3] = proc r.slot) (namePtr : x.regs[14] = r.argv0)
    (code : Immutable x.ram) : GuardCert (argCost r) x (CommitCall r x) := by
  unfold argCost
  refine (measure_args pc ok sp namePtr).bind fun y a => ?_
  refine (copy_arg a code).bind fun z copied => ?_
  refine (store_arg copied).bind fun t stored => ?_
  exact invoke_commit stored bp bx

end Kernel.Proofs.Direct.RoleLoader.Cold
