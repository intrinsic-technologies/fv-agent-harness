import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Open
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {x y : View} {i : Fin 16} {r : Regs} {m n : Ram}

structure Saved (r : Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123fee8 64 = r[3]
  r12 : memLoad m 0x123fef0 64 = r[12]
  r13 : memLoad m 0x123fef8 64 = r[13]
  r14 : memLoad m 0x123ff00 64 = r[14]
  r15 : memLoad m 0x123ff08 64 = r[15]
  bp : memLoad m 0x123ff10 64 = r[5]
  ret : memLoad m 0x123ff18 64 = 0x200cae

theorem Saved.frame (h : Saved r m) (fr : Frame (Window 0x123fee8 56) m n) : Saved r n := by
  have area : Inside (Window 0x123fee8 56) 0x123fee8 56 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  exact ⟨(fr.load (a := 0x123fee8) (n := 64) (area.sub 0 8 (by decide))).trans h.bx,
    (fr.load (a := 0x123fef0) (n := 64) (area.sub 8 8 (by decide))).trans h.r12,
    (fr.load (a := 0x123fef8) (n := 64) (area.sub 16 8 (by decide))).trans h.r13,
    (fr.load (a := 0x123ff00) (n := 64) (area.sub 24 8 (by decide))).trans h.r14,
    (fr.load (a := 0x123ff08) (n := 64) (area.sub 32 8 (by decide))).trans h.r15,
    (fr.load (a := 0x123ff10) (n := 64) (area.sub 40 8 (by decide))).trans h.bp,
    (fr.load (a := 0x123ff18) (n := 64) (area.sub 48 8 (by decide))).trans h.ret⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Open
