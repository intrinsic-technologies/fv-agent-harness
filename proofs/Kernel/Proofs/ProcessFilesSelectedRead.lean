import Kernel.Proofs.ProcessFilesReadCommit
import Kernel.Proofs.ProcessFilesReadFacts

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep phys_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {C : Prop} {x z : View} {s ret : Addr}
  {i : Fin 16} {d : Fin 32} {j : Fin 128}

def SelectedRead (i : Fin 16) (j : Fin 128) (s ret : Addr) (x z : View) : Prop :=
  Post i s ret x z ∧ ((tag x.ram j = 1 ∧ ReadCommit i j s ret x z) ∨
    (tag x.ram j = 2 ∧ Stopped s ret eisdir x z))

theorem SelectedRead.nonblock (r : SelectedRead i j s ret x z) :
    z.regs[0] ≠ KernelObjects.Dispatch.kBlock := by
  rcases r.2 with ⟨_,file⟩ | ⟨_,dir⟩
  · exact ProcessFiles.readNonblocking file.1
  rw [dir.back.result]
  decide

theorem selectedRead (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x)
    (st : Stack s) (ctx : Resident x.ram i) (fs : Files w x.ram)
    (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1)
    (kind : tag x.ram j = 1 ∨ tag x.ram j = 2) :
    ∃ n, HighCert.FileTrack (CopyGuard.Entry i) w C PhysKeep (fun _ => False)
      (UserCopy.Bulk.slotStores true i) n x (SelectedRead i j s ret x) := by
  have used : Used i x j := ⟨d,fd,slot⟩
  have head := HighCert.FileTrack.ofStack (P := CopyGuard.Entry i) (w := w) (C := C)
    (D := fun _ => False) (J := UserCopy.Bulk.slotStores true i)
    (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.branch (j := j) h st arg fd slot) phys_kstack
  rcases kind with file | dir
  · have src := fs.inode_source (x := x) slot file
    obtain ⟨k,run⟩ := commitWithData hw Ci (j := j) h st ctx arg src
    have track := head.bind (k := k) (R := ReadCommit i j s ret x) (by
      rintro y ⟨pc,a⟩
      rw [destination,ite_eq_left file] at pc
      exact run pc a)
    refine ⟨_,track.keep.weaken ?_⟩
    rintro z ⟨r,p⟩
    have eff := ReadEffect.of_file used file r.1
    exact ⟨⟨eff.back,eff,p⟩,.inl ⟨file,r⟩⟩
  have ne : tag x.ram j ≠ 1 := by rw [dir]; decide
  have track := head.bind (k := 10) (R := Stopped s ret eisdir x) (by
    rintro y ⟨pc,a⟩
    rw [destination,ite_eq_right ne,ite_eq_left dir] at pc
    exact (HighCert.FileTrack.ofStack (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.StackCopyU.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.directory pc)) phys_kstack).weaken
      fun _ r => Stopped.spilled h st r.1 r.2)
  refine ⟨_,track.keep.weaken ?_⟩
  rintro z ⟨r,p⟩
  exact ⟨⟨r.back.at_result,.stopped r,p⟩,.inr ⟨dir,r⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysRead
