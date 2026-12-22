import Kernel.Proofs.Loop
import Kernel.Spec.GrubBoot.Loader

namespace Kernel.Proofs.Direct.PrepRam
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure CallPost (l : Loader) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x20a4d0
  sp : y.regs[4] = 0x123fff8
  di : y.regs[7] = 0x2badb002
  si : y.regs[6] = l.info
  ret : WordAt y.ram 0x123fff8 0x20034b
  frame : Frame (Outside 0x123fff8 0x1240000) m y.ram

variable {w : InitialWorld} {e : PlatformEnv} {l : Loader} {m r : Ram} {y : View}

theorem CallPost.push (l : Loader) (m : Ram) (y : View)
    (pc : y.pc = 0x20a4d0) (sp : y.regs[4] = 0x123fff8)
    (di : y.regs[7] = 0x2badb002) (si : y.regs[6] = l.info)
    (store : y.ram = memStore m 0x123fff8 (0x20034b#64)) :
    CallPost l m y := by
  refine ⟨pc,sp,di,si,?_,?_⟩
  · rw [store]
    exact WordAt.write _ _ _
  · rw [store]
    apply Frame.afterWrite _ _ _ (Frame.refl _) (by decide)
    intro p out lo hi
    change 0x123fff8 ≤ p.toNat at lo
    change p.toNat < 0x1240000 at hi
    unfold Outside at out
    omega

end Kernel.Proofs.Direct.PrepRam
