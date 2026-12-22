import Kernel.Proofs.UserCopyRunPreflight
import Kernel.Proofs.RoleLoaderName

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure StackCopy (i : Fin 16) (va q len ret : Addr) (x : View) : Prop where
  pc : x.pc = 0x205b90
  sp : x.regs[4] = 0x123fef8
  bp : x.regs[5] = 0x123ff40
  bx : x.regs[3] = proc i
  dst : x.regs[6] = va
  src : x.regs[2] = q
  size : x.regs[1] = len
  arg : x.regs[7] = proc i
  fetch : memLoad x.ram 0x123fef8 64 = ret

variable {x y : View} {i : Fin 16} {r : Role} {va q len ret : Addr} {m : Ram}

theorem StackCopy.request (h : StackCopy i va q len ret x) (low : ret.toNat < 2^30)
    (data : UserMap.LayoutWords x.ram) (f : Frame (SlotInit.pages i) m x.ram) :
    UserCopy.Bulk.Request m true i va len 0x123feb0 ret x :=
  ⟨⟨h.pc,h.sp,by direct_bounds,h.fetch,low⟩,h.arg,h.dst,h.size,data,f,by decide,by decide⟩

theorem name_address (r : Role) :
    ((0x103ef0000#64 - bump (r.nameSize+1) + 0x100000) &&& 0xfffffffffffffff0) =
      0x103fefff0 := by cases r <;> decide +kernel

end Kernel.Proofs.Direct.RoleLoader
