import Kernel.Proofs.ProcessFileStatFill

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.ProcessFiles.StatRecord
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option pp.structureInstances false

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {y : View} {n : Nat}

def SizeCorrect (m : Ram) (n : Nat) := Resolve.curIsDir m n → inoSize m n = 0

structure Sized (rs : Direct.ProcessRun.Regs) (m : Ram) (n : Nat) (z : View) : Prop where
  done : StatSized rs m z
  bytes : OnStack z.ram (header m n)
  ax : SizeCorrect m n → z.regs[0] = inoSize m n

theorem loadSize (hn : n < 256) (h : Frame statKeep m y.ram) :
    memLoad y.ram (inodeAddr n + 8#64) 64 = inoSize m n := by
  refine h.load (a := inodeAddr n + 8#64) (n := 64) ?_
  have zone := (FsRecovery.Inode.inode hn).sub 8 8 (by decide)
  refine ⟨zone.1,zone.2.1,?_⟩
  intro p lo hi
  refine ⟨Workspace.input (zone.2.2 p lo hi),?_⟩
  have bounds := inodeAddr_bounds hn
  have off : (inodeAddr n + 8#64).toNat = (inodeAddr n).toNat + 8 :=
    fieldAddr_toNat hn (c := 8) (by decide)
  unfold Window
  omega

theorem readSize (a : Filled rs m n y) (hn : n < 256) :
    ∃ cost, Framed.Proof cost y (Sized rs m n) := by
  have h := a.kind
  rcases h.pc with dir | regular
  · refine ⟨2,AvoidCert.atPc dir ?_⟩
    slot_avoid_step (stamp _ _ ip2042ce rfl sameMx rfl) with []
    refine AvoidCert.jump (stamp _ _ ip2042d0 rfl sameMx rfl) 0x2042ea
      (by decide +kernel) (by decide) rfl ?_
    apply AvoidCert.done
    refine ⟨⟨⟨by simpa using h.bx,by simpa using h.bp,by simpa using h.sp,by simpa using h.caller,
      by simpa using h.stride,h.frame⟩,rfl⟩,a.bytes,?_⟩
    intro validDir
    rw [validDir (a.dir dir)] <;> simp
  · refine ⟨1,AvoidCert.atPc regular ?_⟩
    slot_avoid_step (stamp _ _ ip2042e3 rfl sameMx rfl) with [h.ax,Direct.FsRecovery.Inode.size_ea]
    · exact ((FsRecovery.Inode.inode hn).sub 8 8 (by decide)).mono fun _ => Workspace.input
    apply AvoidCert.done
    refine ⟨⟨⟨by simpa using h.bx,by simpa using h.bp,by simpa using h.sp,by simpa using h.caller,
      by simpa using h.stride,h.frame⟩,rfl⟩,a.bytes,?_⟩
    intro _
    simpa using loadSize (y := y) hn h.frame

def Buffered (rs : Direct.ProcessRun.Regs) (m : Ram) (n : Nat) (z : View) :=
  StatCopy rs m z ∧ (SizeCorrect m n → OnStack z.ram (Direct.ProcessFiles.StatRecord.record m n))

theorem storeSize (ready : Sized rs m n y) : Framed.Proof 6 y (Buffered rs m n) := by
  have a := ready.done
  have bp := a.bp
  have sp := a.sp
  apply AvoidCert.atPc a.pc
  slot_avoid_step (stamp _ _ ip2042ea rfl sameMx rfl) with [bp,sp]
  slot_avoid_step (stamp _ _ ip2042ed rfl sameMx rfl) with [bp,sp]
  · slot_guard [bp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip2042f1 rfl sameMx rfl) with [bp,sp]
  slot_avoid_step (stamp _ _ ip2042f5 rfl sameMx rfl) with [bp,sp]
  slot_avoid_step (stamp _ _ ip2042fa rfl sameMx rfl) with [bp,sp]
  refine AvoidCert.call (stamp _ _ ip2042fd rfl sameMx rfl) 0x205b90 0x204302
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  all_goals try rw [sp]
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨⟨⟨rfl,by simp,by simpa using a.caller,by simpa using a.bx,by simp,
    by simp,by simpa using a.stride,?_⟩,?_⟩,?_⟩
  · exact word64_at _ _ _
  · exact statStore _ (statStore _ a.frame (by decide) (by decide)) (by decide) (by decide)
  · intro validDir
    simpa [ready.ax validDir] using ready.bytes.finish

theorem Filled.copy (a : Filled rs m n y) (hn : n < 256) :
    ∃ cost, Framed.Proof cost y (Buffered rs m n) := by
  obtain ⟨p,path⟩ := readSize a hn
  exact ⟨p+6,path.bind (k := 6) fun _ got => storeSize got⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
