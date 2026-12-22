import Kernel.Proofs.UserImageRunLarge

namespace Kernel.Proofs.Direct.UserImage
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open HighCert (Track)
open UserRun (SlotBacked)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2100000

def unchanged (d : Fin 16) (p : Addr) : Prop :=
  ¬Window 0x123fe50 104 p ∧ ¬UserMap.leaves d p ∧ ¬(c6iMetalLayout.slotRange d).contains p

structure Cloned (s d : Fin 16) (m r : Ram) : Prop where
  tree : UserState.Tree r d
  backed : SlotBacked r d
  leaves : ∀ l, Mirrored s d m r l

structure LeavesCopied (s d : Fin 16) (x y : View) : Prop extends LeavesReturned x 0 y where
  frame : Frame (unchanged d) x.ram y.ram
  clone : Cloned s d x.ram y.ram

def LeavesPost (s d : Fin 16) (x y : View) : Prop :=
  (Fits x.ram s d ∧ LeavesCopied s d x y) ∨
  (¬Fits x.ram s d ∧ LeavesReturned x noMem y ∧ y.ram = stored x)

variable {s d : Fin 16} {x y : View} {m r : Ram}

theorem Progress.cloned (h : Progress s d x m 32768 r) : Cloned s d x.ram r := by
  refine ⟨h.tree,h.backed,fun l => h.done l ?_⟩
  have hi := l.valid
  unfold LeafPos.rank
  split <;> omega

theorem Progress.unchanged (h : Progress s d x m 32768 r) :
    Frame (UserImage.unchanged d) x.ram r := by
  refine ((stored_frame x).mono ?_).trans (h.frame.mono ?_)
  · intro p hp
    apply mt _ hp.1
    unfold Window
    omega
  · intro p hp
    refine ⟨?_,hp.2⟩
    apply mt _ hp.1
    unfold Window
    omega

theorem LargeLoop.finish (h : LargeLoop s d x 16384 y)
    (ret : memLoad x.ram 0x123feb8 64 = 0x2057c4) : Cert 10 y (LeavesCopied s d x) := by
  obtain ⟨_,_,p⟩ := h.current
  refine (success_return ret h.pc h.sp p.return_stack).weaken fun z post => ⟨post.1,?_,?_⟩
  · rw [post.2]; exact p.unchanged
  · rw [post.2]; exact p.cloned

end Kernel.Proofs.Direct.UserImage
