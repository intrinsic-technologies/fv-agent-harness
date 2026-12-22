import Kernel.Proofs.PrepQuietReadResident
import Kernel.Proofs.SysTransitionSchedule

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Layout
open Kernel.Proofs.Direct.Schedule (stackTF)

structure AtRead (i : Fin 16) (call z : View) : Prop where
  entry : Caller 0x123fee0 0x200cae z
  arg : z.regs[7] = proc .pinned i
  fd : z.regs[6] = SysTransition.saved call 0x248
  buf : z.regs[2] = SysTransition.saved call 0x250
  len : z.regs[1] = SysTransition.saved call 0x258
  bx : z.regs[3] = stackTF
  stride : z.regs[15] = Schedule.stride i
  ret : memLoad z.ram 0x123ff48 64 = 0x2070b2

variable {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}
  {i : Fin 16} {x y z u : View}

theorem fresh_stack : Stack 0x123fee0 := ⟨by decide,by decide⟩

theorem AtRead.handler (f : SysTransition.Fresh i x y)
    (h : SysTransition.Handler y 0 0x200cae z) : AtRead i y z := by
  have sp : z.regs[4] = 0x123ff18 := (h.keep 4 (by decide) (by decide)).trans f.spAt
  have word := h.word
  rw [sp] at word
  obtain ⟨_,fd,buf,len,_⟩ := h.args 0
  refine ⟨⟨h.pc,sp,fresh_stack.area,word,by decide⟩,
    (h.keep 7 (by decide) (by decide)).trans f.proc,fd,buf,len,
    (h.keep 3 (by decide) (by decide)).trans f.bx,
    (h.keep 15 (by decide) (by decide)).trans f.stride,?_⟩
  rw [h.mem,SysTransition.pushed,f.spAt]
  exact (read_past _ _ _ _ _ (by decide)).trans f.ret.read

theorem AtRead.transfer (h : AtRead i y z) (mt : Matches z u) : AtRead i y u := by
  refine ⟨⟨mt.pc.trans h.entry.pc,by rw [mt.regs,h.entry.sp],fresh_stack.area,
    (mt.mem.load (by direct_bounds)).trans h.entry.fetch,h.entry.low⟩,
    ?_,?_,?_,?_,?_,?_,(mt.mem.load (by direct_bounds)).trans h.ret⟩
  all_goals rw [mt.regs]
  · exact h.arg
  · exact h.fd
  · exact h.buf
  · exact h.len
  · exact h.bx
  · exact h.stride

end Kernel.Proofs.Direct.SlotModel.SysRead
