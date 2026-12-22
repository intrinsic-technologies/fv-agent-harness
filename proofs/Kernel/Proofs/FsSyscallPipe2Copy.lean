import Kernel.Proofs.FsSyscallPipe2Access

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.StackCopy
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {i : Fin 16} {x : View}

structure AtCopy (i : Fin 16) (x : View) : Prop where
  pc : x.pc = 0x202dde
  sp : x.regs[4] = 0x123fed0
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  src : x.regs[2] = 0x123fed8
  len : x.regs[1] = 8

def copyCalled (x : View) : View :=
  ⟨0x205b90,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) (0x202de3 : Addr)⟩

theorem copy_sp (h : AtCopy i x) : x.sp - 8 = 0x123fec8 := by
  simp [View.sp,View.reg,h.sp]

theorem callCopyK (h : AtCopy i x) : SCert 1 x (fun y => y = copyCalled x) := by
  refine Rules.callAt ip202dde 0x205b90 0x202de3 (by decide) rfl (by decide) h.pc ?_ ?_ ?_
    (.done rfl)
  · rw [copy_sp h]
    refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    simp only [BitVec.reduceToNat] at lo hi
    unfold SlotModel.Workspace
    exact Or.inr (Or.inl ⟨by omega,by omega⟩)
  · rw [copy_sp h]; decide
  · rw [copy_sp h]; decide

theorem pages_low (i : Fin 16) {p : Addr} (hp : SlotInit.pages i p) :
    p.toNat < 2^32 ∧ ¬ Window 0x123fec8 8 p := by
  have := (BootPT.slot_bounds i).1
  have := (BootPT.slot_bounds i).2
  unfold SlotInit.pages Window at hp
  unfold Window
  omega

theorem jumpEpilogueK {u y : View} (pc : y.pc = 0x202de3) (sp : y.regs[4] = 0x123fed0)
    (words : Direct.UserCopy.Words 0x123fee8 0x200cae u y.ram) :
    SCert 9 y (fun z => ∃ v, KeepsRegs [4] y.regs v.regs ∧ v.ram = y.ram ∧
      Direct.UserCopy.Returned 0x123fee8 0x200cae u v z) := by
  apply SCert.atPc pc
  s_jump ip202de3 to 0x202d09
  exact epilogueK rfl sp words

end Kernel.Proofs.Direct.SlotModel.FsRun.Pipe2
