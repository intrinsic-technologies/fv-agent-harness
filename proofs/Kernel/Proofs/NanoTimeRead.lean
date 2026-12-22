import Kernel.Proofs.NanoTimeSites
import Kernel.Proofs.ClockExit
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.NanoTime
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

structure ReadPost (s ret : Addr) (x : View) (tick : Addr) (y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+8
  ax : y.regs[0] = tick
  regs : KeepsRegs [0,2,4] x.regs y.regs
  flags : ∃ f : StatusFlags, y.flags = f.store x.flags
  ram : y.ram = x.ram

theorem readReturn {s ret : Addr} {x : View} (sp : x.regs[4] = s)
    (stack : Inside Inputs s 8) (target : ret.toNat < 2^30)
    (fetch : memLoad x.ram s 64 = ret) (tick : Addr) :
    Cert 3 ⟨0x2074f2,ClockRead.stamp x.regs tick,x.flags,x.ram⟩ (ReadPost s ret x tick) := by
  wide_step Clock.ip2074f2
  wide_step Clock.ip2074f6
  refine Cert.retTo Clock.ip2074f9 ret target rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,ClockRead.stamp,sp] using stack
  · simpa [View.sp,View.reg,ClockRead.stamp,sp] using fetch
  apply Cert.done
  refine ⟨rfl,?_,?_,?_,⟨_,rfl⟩,rfl⟩
  · simp [View.put,View.sp,View.reg,ClockRead.stamp,sp]
  · simp [View.put,ClockRead.stamp,Clock.shift_value,shiftCount,Clock.or_value,Clock.combine]
  · intro j hj keep
    simp at keep
    obtain ⟨a,b,c⟩ := keep
    simp [View.put,ClockRead.stamp,Ne.symm a,Ne.symm b,Ne.symm c]

theorem read {s ret : Addr} {x : View} (ip : x.pc = 0x2074f0) (sp : x.regs[4] = s)
    (stack : Inside Inputs s 8) (target : ret.toNat < 2^30)
    (fetch : memLoad x.ram s 64 = ret) :
    Cert 4 x (fun y => ∃ tick, ReadPost s ret x tick y) := by
  apply Cert.atPc ip
  refine Cert.issue Clock.ip2074f0 rfl trivial (fun q => ?_)
  exact (readReturn sp stack target fetch q.tick).weaken fun _ h => ⟨_,h⟩

end Kernel.Proofs.Direct.NanoTime
