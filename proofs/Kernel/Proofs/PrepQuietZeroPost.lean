import Kernel.Proofs.HighCopyZeroEntry

namespace Kernel.Proofs.Direct.PrepQuiet
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 1024
set_option maxHeartbeats 400000

structure Page.Called (x y : View) : Prop where
  pc : y.pc = 0x206f40
  sp : y.regs[4] = 0x123fee8
  arg : y.regs[7] = 0x803000
  regs : KeepsRegs [0,1,4] x.regs y.regs
  ram : y.ram = memStore x.ram 0x123fee8 0x20ac36#64

structure ZeroPost (x y : View) : Prop where
  pc : y.pc = 0x20ac36
  sp : y.regs[4] = 0x123fef0
  regs : KeepsRegs [0,1,4] x.regs y.regs
  frame : Frame (fun p => ¬ Window 0x123fee0 16 p) (ramWriteZeros x.ram 0x803000 4096) y.ram

variable {x y z : View}

theorem ZeroPost.of_call (c : Page.Called x y)
    (h : ZeroPage.Post 0x123fee0 0x20ac36 0x803000 y z) : ZeroPost x z := by
  have saved : Frame (fun p => ¬ Window 0x123fee0 16 p) x.ram y.ram := by
    rw [c.ram]
    refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
    intro p hp lo hi
    change 0x123fee8 ≤ p.toNat at lo
    change p.toNat < 0x123fee8 + 8 at hi
    exact hp (by unfold Window; omega)
  refine ⟨h.pc,h.sp,c.regs.trans h.regs,?_⟩
  intro p hp
  rw [writeZeros_eq,peek_put _ _ _ _ _ (by decide)]
  split
  · rename_i hit
    have byte := HighCopy.cleared_bytes h.cleared (p.toNat - (0x803000 : Addr).toNat) (by omega)
    rw [Nat.add_sub_of_le hit.1,BitVec.ofNat_toNat] at byte
    exact byte
  · rename_i miss
    have out : ¬ Window 0x123fee0 8 p := fun a => hp ⟨a.1,Nat.lt_trans a.2 (by decide)⟩
    exact (h.frame _ ⟨miss,out⟩).trans (saved _ hp)

end Kernel.Proofs.Direct.PrepQuiet
