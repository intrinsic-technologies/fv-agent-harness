import Kernel.Proofs.FamilyFilesFstatFill
import Kernel.Proofs.FamilyFilesFstatRecordSites

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.KernelObjects.FdPipe (ofilePointer)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

structure FstatKind (rs : Direct.ProcessRun.Regs) (m : Ram) (n : BitVec 16) (x : View) : Prop where
  pc : x.pc = 0x202c7f ∨ x.pc = 0x202c6d
  sp : x.regs[4] = 0x123fed0
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = rs[2]
  proc : x.regs[15] = rs[7]
  file : x.regs[14] = ofilePointer n
  bound : (memLoad x.ram (ofilePointer n + 8) 32).toNat < 256
  frame : Frame copy32Keep (fstatStack rs m) x.ram

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {n : BitVec 16} {x y : View} {i : Fin 16}

theorem FstatCleared.kind (a : FstatCleared rs m n x) (valid : Fcntl.Valid n)
    (bound : (memLoad x.ram (ofilePointer n + 8) 32).toNat < 256) :
    Framed.Proof 4 x (FstatKind rs m n) := by
  apply AvoidCert.atPc a.pc
  slot_avoid_step (stamp _ _ ip202c62 rfl sameMx rfl) with [a.file,Direct.Form.load32X,Direct.Form.zeroLoad]
  · exact ofile_inputs _ valid
  slot_avoid_step (stamp _ _ ip202c66 rfl sameMx rfl) with [Direct.RandomRun.dec32]
  slot_avoid_step (stamp _ _ ip202c68 rfl sameMx rfl) with []
  refine AvoidCert.jcc (stamp _ _ ip202c6b rfl sameMx rfl) 0x202c7f 0x202c6d
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,by simpa using a.sp,by simpa using a.bp,by simpa using a.bx,
    by simpa using a.proc,by simpa using a.file,bound,a.frame⟩
  split
  · exact .inl rfl
  · exact .inr rfl

theorem FstatKind.transfer (a : FstatKind rs m n x) (valid : Fcntl.Valid n)
    (mt : Matches x y) : FstatKind rs m n y := by
  refine ⟨by rw [mt.pc]; exact a.pc,by rw [mt.regs,a.sp],by rw [mt.regs,a.bp],
    by rw [mt.regs,a.bx],by rw [mt.regs,a.proc],by rw [mt.regs,a.file],?_,
    a.frame.trans (mt.mem.mono fun _ hp => hp.1)⟩
  rw [mt.mem.load (n := 32) ((ofile8Area valid).mono fun _ hp => hp.input)]
  exact a.bound

def FstatBuilt (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) :=
  FstatPacked rs y ∧ Frame copy32Keep (fstatStack rs m) y.ram

theorem FstatKind.pipe (a : FstatKind rs m n x) (pc : x.pc = 0x202c7f)
    (proc : rs[7] = Direct.ProcessRun.entryAddr i) : Framed.Proof 5 x (FstatBuilt rs m) := by
  have bp := a.bp
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip202c7f rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202c87 rfl sameMx rfl) with [bp,FsRecovery.Fork.storeImm32]
  · slot_guard [bp,FsRecovery.Fork.storeImm32]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip202c8e rfl sameMx rfl) with []
  slot_avoid_step (stamp _ _ ip202c91 rfl sameMx rfl) with
    [Direct.Form.load32X,Direct.Form.zeroLoad,a.proc,proc]
  · exact SlotModel.ProcessRun.proc_input i (off := 700) (n := 4) (by decide)
  slot_avoid_step (stamp _ _ ip202c98 rfl sameMx rfl) with [bp]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨⟨rfl,by simpa using a.sp,by simpa using a.bp,by simpa using a.bx,
    by simp [proc],by simpa using a.proc⟩,?_⟩
  exact fstatStore _ (fstatStore _ (fstatStore _ a.frame (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide)

structure FstatInode (rs : Direct.ProcessRun.Regs) (m : Ram) (idx : Nat) (x : View) : Prop where
  pc : x.pc = 0x2037a0
  sp : x.regs[4] = 0x123fec8
  bp : x.regs[5] = 0x123ff10
  bx : x.regs[3] = rs[2]
  proc : x.regs[15] = rs[7]
  dst : x.regs[7] = 0x123fed8
  index : x.regs[6].setWidth 32 = BitVec.ofNat 32 idx
  ret : memLoad x.ram 0x123fec8 64 = 0x202c7a
  frame : Frame copy32Keep (fstatStack rs m) x.ram

theorem FstatKind.inode (a : FstatKind rs m n x) (pc : x.pc = 0x202c6d)
    (valid : Fcntl.Valid n) :
    Framed.Proof 3 x (FstatInode rs m (memLoad x.ram (ofilePointer n + 8) 32).toNat) := by
  have sp := a.sp
  have bp := a.bp
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ ip202c6d rfl sameMx rfl) with [a.file,Direct.Form.load32X,Direct.Form.zeroLoad]
  · exact (ofile8Area valid).mono fun _ hp => hp.input
  slot_avoid_step (stamp _ _ ip202c71 rfl sameMx rfl) with [bp]
  refine AvoidCert.call (stamp _ _ ip202c75 rfl sameMx rfl) 0x2037a0 0x202c7a
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  all_goals try rw [sp]
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simp,by simpa using a.bp,by simpa using a.bx,by simpa using a.proc,
    by simp,?_,word64_at _ _ _,?_⟩
  · simp
  · exact fstatStore _ a.frame (by decide) (by decide)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
