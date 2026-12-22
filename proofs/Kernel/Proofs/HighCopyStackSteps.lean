import Kernel.Proofs.HighCopyStackLeaf
import Kernel.Proofs.HighCopyStackArgs
import Kernel.Proofs.UserCopyRunSlotLoop

namespace Kernel.Proofs.Direct.SlotModel.StackOnly
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

namespace UserCopy
theorem CallData.area {i : Fin 16} {s : Addr} {m : Ram}
    (h : Direct.UserCopy.CallData i s m) : Inside Workspace (s-8#64) 8 := by
  have := h.lo
  have := h.hi
  have := h.sub
  exact ⟨by omega,by omega,fun p l u => by unfold Workspace; omega⟩

namespace Bulk
open Kernel.Proofs.Direct.UserCopy.Bulk (memcpyRet outArg inArg count)
structure ToCopy (wr : Bool) (s dptr sptr remain p : Addr) (x y : View) : Prop extends
    HighCopy.Args (s-16) (memcpyRet wr) (outArg wr dptr p) (inArg wr sptr p)
      (count wr dptr sptr remain) y where
  mem : y.ram = memStore x.ram (s-8) (memcpyRet wr)
  bp : y.regs[5] = s+64
  bx : y.regs[3] = remain
  src : y.regs[14] = sptr
  dst : y.regs[15] = dptr
  pa : y.regs[12] = p
  size : y.regs[13] = bump (count wr dptr sptr remain)
end Bulk
end UserCopy

highcopy_stack_rule UserCopy.Bulk.lookup
highcopy_stack_rule UserCopy.Bulk.physical
highcopy_stack_rule UserCopy.Bulk.size
highcopy_stack_rule UserCopy.Bulk.copyCall
highcopy_stack_rule UserCopy.Bulk.ToCopy.resume
highcopy_stack_rule UserCopy.Bulk.advance
end Kernel.Proofs.Direct.SlotModel.StackOnly
