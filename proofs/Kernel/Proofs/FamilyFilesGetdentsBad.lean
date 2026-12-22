import Kernel.Proofs.FamilyFilesFstatSlot

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.FdPipe (procAddr slotAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

theorem stack_ws (a : Addr) (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    Inside Workspace a 8 :=
  ⟨by omega,by omega,fun _ _ _ => .inr (.inl ⟨by omega,by omega⟩)⟩

theorem test_nonzero (af : Bool) :
    condHolds 5 (testSpec af (0xfffffffffffffff7 : Addr) 0xfffffffffffffff7) = true := by
  cases af <;> rfl

theorem slot_past' (m : Ram) (a : Addr) (v : BitVec 64) (i : Fin 16) (fd : Addr)
    (small : fd.toNat < 32) (lo : 0x1220000 ≤ a.toNat) (hi : a.toNat ≤ 0x1240000) :
    memLoad (memStore m a v) (procAddr i + fd <<< 2 + 776#64) 16 =
      memLoad m (procAddr i + fd <<< 2 + 776#64) 16 :=
  slot_past m a v i fd small lo hi

theorem jb_valid (n : BitVec 16)
    (h : ¬ condHolds 2 (cmpSpec (BitVec.setWidth 16 (leaSpec 32
      (BitVec.setWidth 64 n + 0xffffffffffffff7f))) 65408) = true) :
    Fcntl.Valid n := by
  rw [condHolds_2,lea_word] at h
  exact Classical.byContradiction fun hv => h ((KernelObjects.FdPipe.lookup_guard n).mpr hv)

theorem getdentsAbove (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = procAddr i) (sp : rs[4] = 0x123ff18)
    (word : memLoad m 0x123ff18 64 = 0x200cae)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0) (bound : 32 ≤ rs[6].toNat) :
    Proof 32 ⟨0x2043b0,rs,fl,m⟩ (Spilled rs m 0xfffffffffffffff7) := by
  have check := getdentsCheck rs fl m i proc
  apply AvoidCert.bind (k := 30) check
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
  case isFalse h =>
    exact absurd (by simpa [StatusFlags.ofRFLAGS_store] using FsRun.BadFd.above _ bound) h
  slot_avoid_step (stamp _ _ ip202118 rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip202119 rfl sameMx) 0x2043e1 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · refine (read_past _ _ _ _ _ (by decide)).trans ?_
    exact read_back _ _ _ (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043e1 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ ip2043e4 rfl sameMx) 0x2045d4 0x2043ea
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    exact h (test_nonzero _)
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
    exact word
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,by simp,by simp,?_⟩
  dsimp only
  exact scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (.refl _) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

theorem getdentsSlot (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = procAddr i) (sp : rs[4] = 0x123ff18)
    (word : memLoad m 0x123ff18 64 = 0x200cae)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0)
    (small : rs[6].toNat < 32) (bad : ¬ Fcntl.Valid (Fcntl.file m i rs[6])) :
    Proof 36 ⟨0x2043b0,rs,fl,m⟩ (Spilled rs m 0xfffffffffffffff7) := by
  have safe := slot_inputs i rs[6] small
  have check := getdentsCheck rs fl m i proc
  apply AvoidCert.bind (k := 34) check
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
  slot_avoid_step (stamp _ _ ip2020f9 rfl sameMx) with [sp,Direct.PrepMap.lea32]
  slot_avoid_step (stamp _ _ ip2020ff rfl sameMx) with [sp,Direct.FsRun.FamilyFiles.cmp16Imm]
  refine AvoidCert.jcc (stamp _ _ ip202103 rfl sameMx) 0x202118 0x202105
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    simp (disch := first | decide | assumption) only [slot_past'] at h
    exact bad (jb_valid _ h)
  slot_avoid_step (stamp _ _ ip202118 rfl sameMx) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip202119 rfl sameMx) 0x2043e1 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · refine (read_past _ _ _ _ _ (by decide)).trans ?_
    exact read_back _ _ _ (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043e1 rfl sameMx) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ ip2043e4 rfl sameMx) 0x2045d4 0x2043ea
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isFalse h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    exact h (test_nonzero _)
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
    exact word
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp,by simp,by simp,?_⟩
  dsimp only
  exact scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (.refl _) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
