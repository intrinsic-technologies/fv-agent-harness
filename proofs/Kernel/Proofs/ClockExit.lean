import Kernel.Proofs.ClockEntry

namespace Kernel.Proofs.Direct.Clock
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

def intact (p : Addr) := ¬ Window 0x123ffb8 40 p ∧ ¬ Window 0x629968 16 p

structure Post (x : View) (epoch tick : Addr) (y : View) : Prop where
  pc : y.pc = 0x208020
  sp : y.regs[4] = 0x123ffe0
  bp : y.regs[5] = x.regs[5]
  bx : y.regs[3] = x.regs[3]
  ax : y.regs[0] = tick
  dx : y.regs[2] = ((tick.extractLsb' 32 32).setWidth 64) <<< 32
  arg : y.regs[7] = epoch
  rest : stays x.regs y.regs
  flags : y.flags = (addSpec 0x123ffc0#64 8#64).2.store x.flags
  start : memLoad y.ram 0x629968 64 = tick
  seconds : memLoad y.ram 0x629970 64 = epoch
  frame : Frame intact x.ram y.ram

theorem combine (t : Addr) :
    ((t.extractLsb' 0 32).setWidth 64 ||| ((t.extractLsb' 32 32).setWidth 64) <<< 32) = t := by
  bv_kernel

theorem shift_value (old : StatusFlags) (of af : Bool) (c : Nat) (x : Addr) :
    (shlSpec old of af c x).1 = x <<< c := rfl

theorem add_value (x y : Addr) : (addSpec x y).1 = x+y := rfl

theorem or_value (af : Bool) (x y : Addr) : (orSpec af x y).1 = x ||| y := rfl

theorem suffix {x y : View} {epoch : Addr} (h : AtRead x epoch y) (tick : Addr) :
    Cert 9 ⟨0x2074f2,ClockRead.stamp y.regs tick,y.flags,y.ram⟩ (Post x epoch tick) := by
  have stack : (ClockRead.stamp y.regs tick)[4] = 0x123ffb8 := by simp [ClockRead.stamp,h.sp]
  clock_exit [stack, h.ram, saved, add_value]
  apply Cert.done
  simp [ClockRead.stamp, h.sp, h.ram, h.temp, h.flags,
    shift_value, shiftCount, or_value, combine, add_value]
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp
  · direct_readback [saved]
  · direct_readback [saved]
  · simp
  · simp
  · simp [h.arg]
  · intro j hj a b c d e f
    simp [Ne.symm a,Ne.symm b,Ne.symm c,Ne.symm d,Ne.symm e]
    exact h.rest j hj a b c d e f
  · rfl
  · direct_readback [saved]
  · direct_readback [saved]
  · unfold intact
    direct_frame [saved]

end Kernel.Proofs.Direct.Clock
