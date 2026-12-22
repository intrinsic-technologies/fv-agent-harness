import Kernel.Proofs.UserAllocRunRangeExit
import Kernel.Proofs.ScheduleRunPrctl

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.UserMap (current)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure RangeDone (s : Fin 16) (st ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = st+24#64
  regs : KeepsRegs [0,1,2,4,6,7,8,9,10,11] x.regs y.regs
  mem : RangeMem s st x.ram y.ram

variable {s : Fin 16} {st ret : Addr} {x y z : View}

theorem RangeExit.inactive (e : RangeExit s st ret x y) (other : ¬ current x.ram s = true) :
    RangeDone s st ret x y :=
  ⟨e.pc.trans (ite_eq_right other),e.sp.trans (ite_eq_right other),e.regs,e.mem⟩

theorem RangeExit.back (e : RangeExit s st ret x y) (same : current x.ram s = true)
    (b : Direct.Schedule.Back y ret z) : RangeDone s st ret x z := by
  refine ⟨b.pc,?_,e.regs.trans (b.keep.mono (by simp)),?_⟩
  · rw [b.sp,e.sp,ite_eq_left same,BitVec.add_assoc]
    rfl
  · rw [b.ram]; exact e.mem

end Kernel.Proofs.Direct.SlotModel.UserAlloc
