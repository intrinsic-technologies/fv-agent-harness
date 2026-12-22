import Kernel.Proofs.SysCallDup2Bridge

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Stack file flags slot_nat flag_nat slot_word flag_inside)
open Kernel.Proofs.Direct.SlotModel.WordCompare.Alloc.Inline (small32)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s sp : Addr} {x : View}

theorem loadsWithFramePointer {y : View} {p : Fin 16} (pushed : Pushed s x y) (arg : x.regs[7] = procAddr p)
    (small : x.regs[6].toNat < 32) (area : Inside Workspace s 40) (lo : 0x1220000 ≤ s.toNat) :
    Kernel.Proofs.Registry.PC.Avoid.Cert ReleaseAll 3 y (fun z => Loaded s x p z ∧ z.regs[5] = y.regs[5]) := by
  have narrow := small32 (Nat.le_of_lt small)
  have a7 : y.regs[7] = procAddr p := (pushed.keep 7 (by decide) (by decide)).trans arg
  have a6 : y.regs[6] = x.regs[6] := pushed.keep 6 (by decide) (by decide)
  have hf := frame_file area lo x p small
  have hg := frame_flags area lo x p small
  rw [← pushed.ram] at hf hg
  apply AvoidCert.atPc pushed.pc
  slot_avoid_step (mark _ _ ip202e41 rfl unchanged) with [a6,narrow]
  slot_avoid_step (mark _ _ ip202e43 rfl unchanged) with [Direct.FsRecovery.Form16.read16,
    Direct.FsRecovery.Form16.halfword,a7,a6,narrow]
  · exact (slot_word p small).mono fun _ => Workspace.input
  slot_avoid_step (mark _ _ ip202e4b rfl unchanged) with [Fcntl.read8X,a7,a6,narrow]
  · exact (flag_inside p small).mono fun _ => Workspace.input
  apply AvoidCert.done
  refine ⟨⟨rfl,?_,?_,?_,?_,?_,pushed.ram⟩,?_⟩
  · simpa using pushed.sp
  · first | rfl | simp
  · rw [← hf]
    simp [file,slotAddr]
  · rw [← hg]
    simp [flags,Fcntl.flagAddr]
  · intro j hj ne
    simp at ne
    obtain ⟨a,b,c,d,f⟩ := ne
    simp [Ne.symm a,Ne.symm b,Ne.symm f]
    exact pushed.keep j hj (by simp; omega)
  · simp

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
