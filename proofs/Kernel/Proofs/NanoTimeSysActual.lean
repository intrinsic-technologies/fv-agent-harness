import Kernel.Proofs.NanoTimeSysBuffer
import Kernel.Proofs.UserMapRunLayout

namespace Kernel.Proofs.Direct.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure CopyInput (s ret : Addr) (x : View) (tick : Addr) (z : View) : Prop where
  pc : z.pc = 0x205b90
  sp : z.regs[4] = s
  di : z.regs[7] = x.regs[7]
  si : z.regs[6] = x.regs[2]
  dx : z.regs[2] = s+16
  cx : z.regs[1] = 16
  r12 : z.regs[12] = x.regs[12]
  r13 : z.regs[13] = x.regs[13]
  fetch : memLoad z.ram s 64 = 0x206e46
  words : Words s ret x z.ram
  seconds : WordAt z.ram (s+16) (secondsField x tick)
  nanos : WordAt z.ram (s+24) (nsec x tick)
  buffer : HighCert.Read z.ram (s+16) (s+16) 16
  frame : Frame (fun p => Inputs p ∧ ¬ Window s.toNat 64 p) x.ram z.ram

variable {s tick ret : Addr} {x y z : View} {i : Fin 16}

theorem AtCopy.actual (h : AtCopy s x tick y) (stack : Stack s)
    (fetch : memLoad x.ram (s+64) 64 = ret) (m : Matches y z) :
    CopyInput s ret x tick z := by
  have keep : Frame (Window (s.toNat+32) 40) y.ram z.ram := by
    apply m.mem.mono
    intro p hp
    unfold Window at hp
    exact .inl (stack.area.2.2 p (by omega) (by omega))
  obtain ⟨secWord,nsWord⟩ := h.source stack
  have buf : Inside Inputs (s+16) 16 := (stack.area.sub 16 16 (by decide)).mono fun _ => .inl
  refine ⟨m.pc.trans h.pc,by rw [m.regs,h.sp],by rw [m.regs,h.di],by rw [m.regs,h.si],
    by rw [m.regs,h.dx],by rw [m.regs,h.cx],by rw [m.regs,h.r12],by rw [m.regs,h.r13],?_,
    (h.words stack fetch).frame stack keep,secWord.frame m.mem (stack.read 16 (by decide)).byte,
    nsWord.frame m.mem (stack.read 24 (by decide)).byte,?_,?_⟩
  · exact (m.mem.load (n := 64) (stack.low.mono fun _ => .inl)).trans h.fetch
  · exact (h.readable stack).frame (m.mem.mono fun p hp => buf.2.2 p hp.1 hp.2)
  · exact ((h.frame stack).mono fun _ hp => hp.2).trans (m.mem.mono fun _ hp => hp.1)

theorem CopyInput.layout (h : CopyInput s ret x tick z) (stack : Stack s)
    (layout : UserMap.LayoutWords x.ram) : UserMap.LayoutWords z.ram := by
  apply layout.frame
  apply h.frame.mono
  intro p hp
  have := stack.lo
  unfold UserMap.layoutArea Window at hp
  exact ⟨.inr (.inr (.inl (by unfold inData; omega))),by unfold Window; omega⟩

end Kernel.Proofs.Direct.NanoTime.Sys
