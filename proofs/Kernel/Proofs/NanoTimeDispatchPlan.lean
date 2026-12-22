import Kernel.Proofs.NanoTimeDispatch
import Kernel.Proofs.NanoTimeSysStore
import Kernel.Proofs.UserMapRunLayout

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {s ret : Addr} {u : Fin 16} {x y z : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {b₀ b : PlatformState}

structure Selected (u : Fin 16) (s ret : Addr) (x z : View) : Prop where
  pc : z.pc = 0x206da0
  proc : z.regs[7] = Transport.proc KernelLinkMap.pinned u
  id : z.regs[6] = selector x
  dest : z.regs[2] = destination x
  sp : z.regs[4] = s+64
  word : memLoad z.ram (s+64) 64 = ret
  regs : KeepsRegs [0,1,2,6,8,9] x.regs z.regs
  frame : Frame (fun p => Inputs p ∧ ¬ Window s.toNat 64 p) x.ram z.ram
  freq : Direct.NanoTime.mhz z.ram = Direct.NanoTime.mhz x.ram
  boot : Direct.NanoTime.boot z.ram = Direct.NanoTime.boot x.ram
  epoch : Direct.NanoTime.Sys.epoch z.ram = Direct.NanoTime.Sys.epoch x.ram

theorem selected (call : SysTransition.Caller u ret x) (stack : Direct.NanoTime.Sys.Stack s)
    (sp : x.regs[4] = s+64) (h : SysTransition.Handler x 32 ret y) (m : Matches y z) :
    Selected u s ret x z := by
  obtain ⟨id,dst,top⟩ := args h
  have pos := top.trans sp
  have word : memLoad y.ram (s+64) 64 = ret := by rw [← pos]; exact h.word
  have hi := stack.hi
  have lo := stack.lo
  have topNat : x.regs[4].toNat = s.toNat+64 := by
    rw [sp]; exact addr_sum s 64 (by omega)
  have frame : Frame (fun p => Inputs p ∧ ¬ Window s.toNat 64 p) x.ram z.ram := by
    have mem := m.mem
    rw [h.mem] at mem
    refine ((pushed_frame call).mono ?_).trans (mem.mono fun _ hp => hp.1)
    rintro p ⟨_,hp⟩
    unfold Window at *
    omega
  refine ⟨m.pc.trans h.pc,?_,by rw [m.regs,id],by rw [m.regs,dst],by rw [m.regs,pos],
    (m.mem.load (n := 64) (stack.read 64 (by decide))).trans word,
    by rw [m.regs]; exact h.keep,frame,?_,?_,?_⟩
  · rw [m.regs,h.keep 7 (by decide) (by decide),call.proc]
  · exact (m.mem.load (n := 64) Direct.NanoTime.mhz_input).trans (dispatch_freq call h)
  · apply frame.load
    refine ⟨by decide,by decide,fun p l r => ⟨Direct.NanoTime.boot_input.2.2 p l r,?_⟩⟩
    change p.toNat < 0x629970 at r
    unfold Window
    omega
  · apply frame.load
    refine ⟨by decide,by decide,fun p l r => ⟨Direct.NanoTime.Sys.epoch_input.2.2 p l r,?_⟩⟩
    change p.toNat < 0x629978 at r
    unfold Window
    omega

theorem Selected.layout (h : Selected u s ret x z) (stack : Direct.NanoTime.Sys.Stack s)
    (layout : UserMap.LayoutWords x.ram) : UserMap.LayoutWords z.ram := by
  apply layout.frame
  apply h.frame.mono
  intro p hp
  have := stack.lo
  unfold UserMap.layoutArea Window at hp
  exact ⟨.inr (.inr (.inl (by unfold inData; omega))),by unfold Window; omega⟩

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
