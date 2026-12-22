import Kernel.Proofs.FamilyFilesGetdentsBad

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.FdPipe (procAddr slotAddr ofilePointer)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

theorem test_zero64 (af : Bool) : condHolds 5 (testSpec af (0 : Addr) 0) = false := by
  cases af <;> rfl

theorem jb_invalid (n : BitVec 16)
    (h : condHolds 2 (cmpSpec (BitVec.setWidth 16 (leaSpec 32
      (BitVec.setWidth 64 n + 0xffffffffffffff7f))) 65408) = true) :
    ¬ Fcntl.Valid n := by
  rw [condHolds_2,lea_word] at h
  exact (KernelObjects.FdPipe.lookup_guard n).mp h

theorem ofile_nat (n : BitVec 16) (hv : Fcntl.Valid n) :
    (ofilePointer n).toNat = 0x211d60 + 24 * (n.toNat - 1) := by
  obtain ⟨lo,hi⟩ := hv
  dsimp only [ofilePointer,Kernel.Proofs.SymbolRegions.ofilesRegion]
  bv_omega

theorem ofile4_nat (n : BitVec 16) (hv : Fcntl.Valid n) :
    (ofilePointer n + 4).toNat = 0x211d64 + 24 * (n.toNat - 1) := by
  have e := ofile_nat n hv
  have l := hv.2
  bv_omega

theorem ofile_inputs (n : BitVec 16) (hv : Fcntl.Valid n) :
    Inside Inputs (ofilePointer n + 4) 4 := by
  have p := ofile4_nat n hv
  have l := hv.2
  exact (show Inside Workspace (ofilePointer n + 4) 4 from
    ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩).mono fun _ => Workspace.input

theorem kind_eq {v : BitVec 32}
    (h : ¬ condHolds 5 (cmpSpec v 2) = true) : v = 2 := by
  rw [condHolds_5] at h
  simpa [cmpSpec_ZF] using h

theorem dec_fst {n : Nat} (f : StatusFlags) (x : BitVec n) : (decSpec f x).fst = x - 1 := rfl

theorem ptr_eq (n : BitVec 16) (pos : 0 < n.toNat) :
    BitVec.setWidth 64 (BitVec.setWidth 32 n - 1#32) <<< 3 +
      BitVec.setWidth 64 (BitVec.setWidth 32 n - 1#32) <<< 4 + 2170208#64 = ofilePointer n := by
  rw [← KernelObjects.FdPipe.lookup_address n pos]
  have hn : n ≠ 0 := by intro h; simp [h] at pos
  bv_kernel

theorem ofile_past (m : Ram) (a : Addr) (v : BitVec 64) (n : BitVec 16) (hv : Fcntl.Valid n)
    (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat ≤ 0x1240000) :
    memLoad (memStore m a v) (ofilePointer n + 4#64) 32 = memLoad m (ofilePointer n + 4#64) 32 := by
  have e : (ofilePointer n + 4#64).toNat = 0x211d64 + 24 * (n.toNat - 1) := ofile4_nat n hv
  have l := hv.2
  exact read_past _ _ _ _ _ ⟨by omega,by omega,.inr (by omega)⟩

theorem slot_term (m : Ram) (i : Fin 16) (fd : Addr) :
    Fcntl.file m i fd = memLoad m (procAddr i + fd <<< 2 + 776#64) 16 := rfl

theorem getdentsNotDir (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = procAddr i) (sp : rs[4] = 0x123ff18)
    (word : memLoad m 0x123ff18 64 = 0x200cae)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0)
    (small : rs[6].toNat < 32) (valid : Fcntl.Valid (Fcntl.file m i rs[6]))
    (kind' : memLoad m (ofilePointer (Fcntl.file m i rs[6]) + 4) 32 ≠ 2) :
    Proof 45 ⟨0x2043b0,rs,fl,m⟩ (Spilled rs m 0xffffffffffffffec) := by
  have safe := slot_inputs i rs[6] small
  rw [slot_term] at valid kind'
  have o4' : (ofilePointer (memLoad m (procAddr i + rs[6] <<< 2 + 776#64) 16) + 4#64).toNat =
      0x211d64 + 24 * ((memLoad m (procAddr i + rs[6] <<< 2 + 776#64) 16).toNat - 1) :=
    ofile4_nat _ valid
  have kind4 : memLoad m (ofilePointer (memLoad m (procAddr i + rs[6] <<< 2 + 776#64) 16) + 4#64)
      32 ≠ 2#32 := kind'
  have vb := valid.2
  have check := getdentsCheck rs fl m i proc
  apply AvoidCert.bind (k := 43) check
  rintro _ rfl
  simp only [tested,cap,↓reduceIte]
  slot_avoid_step (stamp _ _ ip2043bd rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043be rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2043c1 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c3 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c5 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c7 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c9 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043ca rfl sameMx) with [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ ip2043ce rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2043d1 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043d5 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2043d9 rfl sameMx) with [sp]
  refine AvoidCert.call (stamp _ _ ip2043dc rfl sameMx) 0x2020e0 0x2043e1
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2020e0 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2020e1 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2020e4 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2020eb rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ ip2020ef rfl sameMx) 0x202118 0x2020f1
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    rw [Direct.PrepParams.cmp_ja] at h
    simp at h
    omega
  slot_avoid_step (stamp _ _ ip2020f1 rfl sameMx) with [sp,proc,Direct.FsRecovery.Form16.halfword]
  · exact safe
  simp (disch := first | decide | assumption) only [slot_past']
  slot_avoid_step (stamp _ _ ip2020f9 rfl sameMx) with [sp,Direct.PrepMap.lea32]
  slot_avoid_step (stamp _ _ ip2020ff rfl sameMx) with [sp,Direct.FsRun.FamilyFiles.cmp16Imm]
  refine AvoidCert.jcc (stamp _ _ ip202103 rfl sameMx) 0x202118 0x202105
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    exact jb_invalid _ h valid
  slot_avoid_step (stamp _ _ ip202105 rfl sameMx) with [sp,Direct.RandomRun.dec32]
  slot_avoid_step (stamp _ _ ip202107 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip20210b rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip202113 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202116 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip202118 rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip202119 rfl sameMx) 0x2043e1 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    exact read_back _ _ _ (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043e1 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ ip2043e4 rfl sameMx) 0x2045d4 0x2043ea
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    exact Bool.false_ne_true ((test_zero64 _).symm.trans h)
  slot_avoid_step (stamp _ _ ip2043ea rfl sameMx) with [sp,read_back]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2043ee rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2043f5 rfl sameMx) with [sp,Direct.ProcessRun.cmpDword]
  · simpa [dec_fst,ptr_eq _ valid.1] using ofile_inputs _ valid
  refine AvoidCert.jcc32 (stamp _ _ ip2043f9 rfl sameMx) 0x2045d4 0x2043ff
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    have hk := kind_eq h
    simp [dec_fst,ptr_eq _ valid.1] at hk
    simp (disch := first | decide | assumption) only [ofile_past] at hk
    exact kind4 hk
  slot_avoid_step (stamp _ _ ip2045d4 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2045d8 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2045d9 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2045db rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2045dd rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2045df rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2045e1 rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip2045e2 rfl sameMx) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    exact word
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,by simp,by simp,?_⟩
  dsimp only
  exact scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (.refl _) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

theorem kind_ne {v : BitVec 32} (h : condHolds 5 (cmpSpec v 2) = true) : v ≠ 2 := by
  rw [condHolds_5,cmpSpec_ZF] at h
  simpa using h

theorem len_short {x : Addr} (h : ¬ condHolds 2 (cmpSpec x 72) = true) : 72 ≤ x.toNat := by
  rw [condHolds_2,X86Proofs.Refine.cmpSpec_CF] at h
  simpa using h

theorem getdentsShort (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = procAddr i) (sp : rs[4] = 0x123ff18)
    (word : memLoad m 0x123ff18 64 = 0x200cae)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0)
    (small : rs[6].toNat < 32) (valid : Fcntl.Valid (Fcntl.file m i rs[6]))
    (dir : memLoad m (ofilePointer (Fcntl.file m i rs[6]) + 4) 32 = 2)
    (short : rs[1].toNat < 72) :
    Proof 48 ⟨0x2043b0,rs,fl,m⟩ (Spilled rs m 0xffffffffffffffea) := by
  have safe := slot_inputs i rs[6] small
  rw [slot_term] at valid dir
  have o4' : (ofilePointer (memLoad m (procAddr i + rs[6] <<< 2 + 776#64) 16) + 4#64).toNat =
      0x211d64 + 24 * ((memLoad m (procAddr i + rs[6] <<< 2 + 776#64) 16).toNat - 1) :=
    ofile4_nat _ valid
  have dir4 : memLoad m (ofilePointer (memLoad m (procAddr i + rs[6] <<< 2 + 776#64) 16) + 4#64)
      32 = 2#32 := dir
  have vb := valid.2
  have check := getdentsCheck rs fl m i proc
  apply AvoidCert.bind (k := 46) check
  rintro _ rfl
  simp only [tested,cap,↓reduceIte]
  slot_avoid_step (stamp _ _ ip2043bd rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043be rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2043c1 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c3 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c5 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c7 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c9 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043ca rfl sameMx) with [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ ip2043ce rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2043d1 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043d5 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2043d9 rfl sameMx) with [sp]
  refine AvoidCert.call (stamp _ _ ip2043dc rfl sameMx) 0x2020e0 0x2043e1
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2020e0 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2020e1 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2020e4 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2020eb rfl sameMx) with [sp]
  refine AvoidCert.jcc (stamp _ _ ip2020ef rfl sameMx) 0x202118 0x2020f1
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    rw [Direct.PrepParams.cmp_ja] at h
    simp at h
    omega
  slot_avoid_step (stamp _ _ ip2020f1 rfl sameMx) with [sp,proc,Direct.FsRecovery.Form16.halfword]
  · exact safe
  simp (disch := first | decide | assumption) only [slot_past']
  slot_avoid_step (stamp _ _ ip2020f9 rfl sameMx) with [sp,Direct.PrepMap.lea32]
  slot_avoid_step (stamp _ _ ip2020ff rfl sameMx) with [sp,Direct.FsRun.FamilyFiles.cmp16Imm]
  refine AvoidCert.jcc (stamp _ _ ip202103 rfl sameMx) 0x202118 0x202105
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    exact jb_invalid _ h valid
  slot_avoid_step (stamp _ _ ip202105 rfl sameMx) with [sp,Direct.RandomRun.dec32]
  slot_avoid_step (stamp _ _ ip202107 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip20210b rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip202113 rfl sameMx) with [sp]
  · slot_guard [sp]
  · exact SysTransition.History.LoaderBoundary.protectedConst (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202116 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip202118 rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip202119 rfl sameMx) 0x2043e1 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    exact read_back _ _ _ (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043e1 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ ip2043e4 rfl sameMx) 0x2045d4 0x2043ea
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    exact Bool.false_ne_true ((test_zero64 _).symm.trans h)
  slot_avoid_step (stamp _ _ ip2043ea rfl sameMx) with [sp,read_back]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2043ee rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2043f5 rfl sameMx) with [sp,Direct.ProcessRun.cmpDword]
  · simpa [dec_fst,ptr_eq _ valid.1] using ofile_inputs _ valid
  refine AvoidCert.jcc32 (stamp _ _ ip2043f9 rfl sameMx) 0x2045d4 0x2043ff
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    have hk := kind_ne h
    simp [dec_fst,ptr_eq _ valid.1] at hk
    simp (disch := first | decide | assumption) only [ofile_past] at hk
    exact hk dir4
  slot_avoid_step (stamp _ _ ip2043ff rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip204406 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ ip20440a rfl sameMx) 0x2045d4 0x204410
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    have hl := len_short h
    omega
  slot_avoid_step (stamp _ _ ip2045d4 rfl sameMx) with [sp]
  slot_avoid_step (stamp _ _ ip2045d8 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2045d9 rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2045db rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2045dd rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2045df rfl sameMx) with [sp]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2045e1 rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip2045e2 rfl sameMx) 0x200cae (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    exact word
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,by simp,by simp,?_⟩
  dsimp only
  exact scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (.refl _) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
