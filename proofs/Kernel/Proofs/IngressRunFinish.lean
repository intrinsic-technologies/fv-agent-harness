import Kernel.Proofs.IngressRunVerdict
import Kernel.Proofs.IngressRunAnswer
import Kernel.Proofs.IngressRunSlot

namespace Kernel.Proofs.Direct.IngressFilter
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {D : Addr → Prop} {x y z : View} {cfg : FilterConfig} {f : ByteArray}

structure Finished (cfg : FilterConfig) (f : ByteArray) (x y : View) : Prop
    extends Returned cfg f x y where
  one : y.regs[1] = 0
  seven : y.regs[7] = bump (f.size-1)
  eight : y.regs[8] = 0
  nine : y.regs[9] = 0
  ten : y.regs[10] = 0
  eleven : y.regs[11] = bump (stopIndex f.size)

def finishPCs : List Addr :=
  [0x2077bf,0x2077c1,0x2077c4,0x2077c7,0x2077c9,0x2077cc,0x2077cf,0x2077d2]

theorem Verdict.finish (h : Verdict x cfg f y)
    (stack : Inside Inputs x.sp 8) (ret : memLoad x.ram x.sp 64 = 0x2097bd) :
    Leaf D finishPCs y (Finished cfg f x) := by
  refine (answer D h.ip).bind fun _ a => (clearScratch D a.ip).bind fun z c => ?_
  have keep : KeepsRegs [0,1,7,8,9,10,11] x.regs z.regs :=
    (h.keep.trans (a.keep.mono (by simp))).trans (c.keep.mono (by simp))
  have sp : z.sp = x.sp := keep 4 (by decide) (by decide)
  have ram := c.ram.trans (a.ram.trans h.ram)
  refine (returnStep D c.ip (sp.symm ▸ stack) (by rw [ram,sp]; exact ret)).weaken
    fun t b => ⟨⟨b.ip,?_,b.sp.trans (by rw [sp]),?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · rw [b.keep 0 (by decide) (by decide),c.keep 0 (by decide) (by decide),a.result]
    simp only [h.result]
  · exact (keep.mono (by simp)).trans (b.keep.mono (by simp))
  · rw [b.ram,ram]; exact .refl _
  · rw [b.keep 1 (by decide) (by decide),c.one]
  · rw [b.keep 7 (by decide) (by decide),c.keep 7 (by decide) (by decide),
      a.keep 7 (by decide) (by decide),h.limit]
  · rw [b.keep 8 (by decide) (by decide),c.eight]
  · rw [b.keep 9 (by decide) (by decide),c.nine]
  · rw [b.keep 10 (by decide) (by decide),c.ten]
  · rw [b.keep 11 (by decide) (by decide),c.keep 11 (by decide) (by decide),
      a.keep 11 (by decide) (by decide),h.cursor]

theorem Finished.before (h : Finished cfg f y z) (g : Guarded x y) : Finished cfg f x z := by
  have sp : y.sp = x.sp := g.keep 4 (by decide) (by decide)
  refine ⟨⟨h.pc,h.result,h.sp.trans (by rw [sp]),(g.keep.mono (by simp)).trans h.keep,?_⟩,
    h.one,h.seven,h.eight,h.nine,h.ten,h.eleven⟩
  rw [← g.ram]
  exact h.frame

theorem Finished.after (h : Finished cfg f x y) (m : Matches y z) : Finished cfg f x z :=
  ⟨h.toReturned.after m,by rw [m.regs,h.one],by rw [m.regs,h.seven],by rw [m.regs,h.eight],
    by rw [m.regs,h.nine],by rw [m.regs,h.ten],by rw [m.regs,h.eleven]⟩

end Kernel.Proofs.Direct.IngressFilter
