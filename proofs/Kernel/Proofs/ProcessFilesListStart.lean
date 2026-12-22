import Kernel.Proofs.ProcessFilesListLimit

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
set_option maxHeartbeats 950000
set_option pp.structureInstances false

theorem listLookup (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = procAddr i) (sp : rs[4] = 0x123ff18)
    (word : memLoad m 0x123ff18 64 = 0x200cae)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0)
    (small : rs[6].toNat < 32) (valid : Fcntl.Valid (Fcntl.file m i rs[6]))
    (dir : memLoad m (ofilePointer (Fcntl.file m i rs[6]) + 4) 32 = 2)
    (space : 72 ≤ rs[1].toNat) :
    Framed.Proof 40 ⟨0x2043b0,rs,fl,m⟩ (fun y =>
      DentsLookup rs m (Fcntl.file m i rs[6]) y ∧ y.regs[15] = rs[1]) := by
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
  refine ⟨?_,by simp⟩
  refine ⟨rfl,by simp,by simp [dec_fst,ptr_eq _ valid.1],by simp [proc],
    by simp [dec_fst,ptr_eq _ valid.1],?_,?_⟩
  · refine dentsSaves rs m _ word _ ?_
    simp [dec_fst,ptr_eq _ valid.1]
  · exact dentsSpills rs m _

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {x y : View}

structure ListStart (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16) (x : View) : Prop where
  loop : DentsLoop rs m n 0 x
  capacity : (memLoad x.ram 0x123fec8 64).toNat = min rs[1].toNat 4096 / 72
  directory : x.regs[14] = (memLoad x.ram (ofilePointer n + 8) 32).setWidth 64
  cursor : x.regs[12] = memLoad x.ram (ofilePointer n + 16) 64

theorem DentsLookup.listStart (h : DentsLookup rs m n x) (len : x.regs[15] = rs[1])
    (valid : Fcntl.Valid n) :
    Framed.Proof 11 x (ListStart rs m n) := by
  have bp := h.bp
  have e := ofile_nat n valid
  have upper := valid.2
  have addr : (ofilePointer n + 8).toNat = 0x211d68 + 24 * (n.toNat - 1) := by bv_omega
  apply AvoidCert.atPc h.pc
  slot_avoid_step (stamp _ _ ip204410 rfl sameMx rfl) with [bp,h.proc]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip204414 rfl sameMx rfl) with [Direct.Form.cmpImm32]
  slot_avoid_step (stamp _ _ ip20441b rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip204420 rfl sameMx rfl) with [Direct.Form.cmov64,StatusFlags.ofRFLAGS_store]
  slot_avoid_step (stamp _ _ ip204424 rfl sameMx rfl) with [Direct.Form.imm64]
  slot_avoid_step (stamp _ _ ip20442e rfl sameMx rfl) with [Direct.Form.mul64,Direct.NanoTime.Sys.highPart]
  slot_avoid_step (stamp _ _ ip204431 rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip204435 rfl sameMx rfl) with [h.file,Direct.Form.load32X,Direct.Form.zeroLoad]
  · exact (show Inside Workspace (ofilePointer n + 8) 4 from
      ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩).mono fun _ => Workspace.input
  slot_avoid_step (stamp _ _ ip204439 rfl sameMx rfl) with [h.file]
  · exact ofile16Inputs valid
  slot_avoid_step (stamp _ _ ip20443d rfl sameMx rfl) with []
  refine AvoidCert.jump (stamp _ _ ip20443f rfl sameMx rfl) 0x204461
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,?_,by simp,by simp⟩
  · refine ⟨rfl,by simpa using h.sp,by simpa using h.bp,by simp,
      by decide,?_⟩
    exact h.initialize _ (dentsLimit x.regs[15])
  · let q := (mulResult (cmovSpec (condHolds 2 (cmpSpec x.regs[15] 4096)) 4096 x.regs[15])
      0x38e38e38e38e38f).2
    have cap : q.toNat = min rs[1].toNat 4096 / 72 := by
      rw [← len]
      exact listLimit _
    exact (congrArg BitVec.toNat (word64_at (memStore x.ram 0x123fed8 rs[7]) 0x123fec8 q)).trans cap

theorem ListStart.transfer (start : ListStart rs m n x) (mt : Matches x y)
    (valid : Fcntl.Valid n) : ListStart rs m n y := by
  have off := ofile_nat n valid
  have hi := valid.2
  have addr : (ofilePointer n + 8).toNat = 0x211d68 + 24 * (n.toNat - 1) := by bv_omega
  have inside : Inside Inputs (ofilePointer n + 8) 4 :=
    (show Inside Workspace (ofilePointer n + 8) 4 from
      ⟨by omega,by omega,fun _ _ _ => .inl ⟨by omega,by omega⟩⟩).mono fun _ => Workspace.input
  refine ⟨start.loop.transfer mt,?_,?_,?_⟩
  · rw [mt.mem.load (n := 64) (a := 0x123fec8) (by direct_bounds),start.capacity]
  · rw [mt.regs,start.directory,mt.mem.load (n := 32) inside]
  · rw [mt.regs,start.cursor,mt.mem.load (n := 64) (ofile16Inputs valid)]

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
