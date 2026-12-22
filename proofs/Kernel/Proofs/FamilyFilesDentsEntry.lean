import Kernel.Proofs.FamilyFilesStatCall
import Kernel.Proofs.FamilyFilesGetdentsKind

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.FdPipe (procAddr slotAddr ofilePointer)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked getdentsCheck
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed getdentsCheck

structure DentsSaved (rs : Direct.ProcessRun.Regs) (n : BitVec 16) (m : Ram) : Prop where
  dst : memLoad m 0x123fed0 64 = rs[2]
  file : memLoad m 0x123fee0 64 = ofilePointer n
  bx : memLoad m 0x123fee8 64 = rs[3]
  stride : memLoad m 0x123ff08 64 = rs[15]
  ret : memLoad m 0x123ff18 64 = 0x200cae

structure DentsLookup (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16) (x : View) : Prop where
  pc : x.pc = 0x204410
  sp : x.regs[4] = 0x123fec0
  bp : x.regs[5] = 0x123ff10
  proc : x.regs[3] = rs[7]
  file : x.regs[1] = ofilePointer n
  saved : DentsSaved rs n x.ram
  frame : Frame (fun p => ¬ Scratch p) m x.ram

def dentsStack (rs : Direct.ProcessRun.Regs) (m : Ram) (ptr : Addr) : Ram :=
  let high := memStore (memStore (memStore m 0x123ff10 rs[5]) 0x123ff08 rs[15]) 0x123ff00 rs[14]
  let spills := memStore (memStore (memStore high 0x123fef8 rs[13]) 0x123fef0 rs[12]) 0x123fee8 rs[3]
  let call := memStore (memStore spills 0x123fed0 rs[2]) 0x123feb8 (0x2043e1 : Addr)
  memStore (memStore call 0x123feb0 (0x123ff10 : Addr)) 0x123fee0 ptr

theorem dentsSaves (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16)
    (word : memLoad m 0x123ff18 64 = 0x200cae) (ptr : Addr) (eq : ptr = ofilePointer n) :
    DentsSaved rs n (dentsStack rs m ptr) := by
  subst ptr
  unfold dentsStack
  constructor
  · refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    exact word64_at _ _ _
  · exact word64_at _ _ _
  · refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    exact word64_at _ _ _
  · refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    exact word64_at _ _ _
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

theorem dentsSpills (rs : Direct.ProcessRun.Regs) (m : Ram) (ptr : Addr) :
    Frame (fun p => ¬ Scratch p) m (dentsStack rs m ptr) := by
  unfold dentsStack
  exact scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (.refl _) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

theorem dentsLookup (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = procAddr i) (sp : rs[4] = 0x123ff18)
    (word : memLoad m 0x123ff18 64 = 0x200cae)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0)
    (small : rs[6].toNat < 32) (valid : Fcntl.Valid (Fcntl.file m i rs[6]))
    (dir : memLoad m (ofilePointer (Fcntl.file m i rs[6]) + 4) 32 = 2)
    (space : 72 ≤ rs[1].toNat) :
    Framed.Proof 40 ⟨0x2043b0,rs,fl,m⟩ (DentsLookup rs m (Fcntl.file m i rs[6])) := by
  have safe := slot_inputs i rs[6] small
  rw [slot_term] at valid dir ⊢
  have o4' : (ofilePointer (memLoad m (procAddr i + rs[6] <<< 2 + 776#64) 16) + 4#64).toNat =
      0x211d64 + 24 * ((memLoad m (procAddr i + rs[6] <<< 2 + 776#64) 16).toNat - 1) :=
    ofile4_nat _ valid
  have dir4 : memLoad m (ofilePointer (memLoad m (procAddr i + rs[6] <<< 2 + 776#64) 16) + 4#64)
      32 = 2#32 := dir
  have vb := valid.2
  have check := Framed.getdentsCheck rs fl m i proc
  apply AvoidCert.bind (k := 38) check
  rintro _ rfl
  simp only [tested,cap,↓reduceIte]
  slot_avoid_step (stamp _ _ ip2043bd rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043be rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip2043c1 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c3 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c5 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c7 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043c9 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043ca rfl sameMx rfl) with [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ ip2043ce rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip2043d1 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043d5 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip2043d9 rfl sameMx rfl) with [sp]
  refine AvoidCert.call (stamp _ _ ip2043dc rfl sameMx rfl) 0x2020e0 0x2043e1
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2020e0 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2020e1 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip2020e4 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip2020eb rfl sameMx rfl) with [sp]
  refine AvoidCert.jcc (stamp _ _ ip2020ef rfl sameMx rfl) 0x202118 0x2020f1
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    rw [Direct.PrepParams.cmp_ja] at h
    simp at h
    omega
  slot_avoid_step (stamp _ _ ip2020f1 rfl sameMx rfl) with [sp,proc,Direct.FsRecovery.Form16.halfword]
  · exact safe
  simp (disch := first | decide | assumption) only [slot_past']
  slot_avoid_step (stamp _ _ ip2020f9 rfl sameMx rfl) with [sp,Direct.PrepMap.lea32]
  slot_avoid_step (stamp _ _ ip2020ff rfl sameMx rfl) with [sp,Direct.FsRun.FamilyFiles.cmp16Imm]
  refine AvoidCert.jcc (stamp _ _ ip202103 rfl sameMx rfl) 0x202118 0x202105
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    exact jb_invalid _ h valid
  slot_avoid_step (stamp _ _ ip202105 rfl sameMx rfl) with [sp,Direct.RandomRun.dec32]
  slot_avoid_step (stamp _ _ ip202107 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip20210b rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip202113 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202116 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip202118 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  refine AvoidCert.retTo (stamp _ _ ip202119 rfl sameMx rfl) 0x2043e1 (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · slot_guard [sp]
  · refine (read_past _ _ _ _ _ (by decide)).trans ?_
    refine (read_past _ _ _ _ _ (by decide)).trans ?_
    exact read_back _ _ _ (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2043e1 rfl sameMx rfl) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ ip2043e4 rfl sameMx rfl) 0x2045d4 0x2043ea
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    exact Bool.false_ne_true ((test_zero64 _).symm.trans h)
  slot_avoid_step (stamp _ _ ip2043ea rfl sameMx rfl) with [sp,read_back]
  · slot_guard [sp]
  slot_avoid_step (stamp _ _ ip2043ee rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip2043f5 rfl sameMx rfl) with [sp,Direct.ProcessRun.cmpDword]
  · simpa [dec_fst,ptr_eq _ valid.1] using ofile_inputs _ valid
  refine AvoidCert.jcc32 (stamp _ _ ip2043f9 rfl sameMx rfl) 0x2045d4 0x2043ff
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    have hk := kind_ne h
    simp [dec_fst,ptr_eq _ valid.1] at hk
    simp (disch := first | decide | assumption) only [ofile_past] at hk
    exact hk dir4
  slot_avoid_step (stamp _ _ ip2043ff rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip204406 rfl sameMx rfl) with [sp]
  refine AvoidCert.jcc32 (stamp _ _ ip20440a rfl sameMx rfl) 0x2045d4 0x204410
    (by decide +kernel) rfl (by decide) rfl ?_
  split
  case isTrue h =>
    exfalso
    simp only [StatusFlags.ofRFLAGS_store] at h
    rw [condHolds_2,X86Proofs.Refine.cmpSpec_CF] at h
    simp at h
    omega
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simp [dec_fst,ptr_eq _ valid.1],by simp [proc],
    by simp [dec_fst,ptr_eq _ valid.1],?_,?_⟩
  · refine dentsSaves rs m _ word _ ?_
    simp [dec_fst,ptr_eq _ valid.1]
  · exact dentsSpills rs m _

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
