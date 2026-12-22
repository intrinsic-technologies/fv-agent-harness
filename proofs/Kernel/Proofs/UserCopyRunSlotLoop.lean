import Kernel.Proofs.UserCopyRunSlotUAccess
import Kernel.Proofs.UserCopyRunMemcpy
import Kernel.Proofs.HighCopySlot
import Kernel.Proofs.IngressRunLogic

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

slot_rule UserCopy.Bulk.ip2059fa
slot_rule UserCopy.Bulk.ip2059fd
slot_rule UserCopy.Bulk.ip205a00
slot_rule UserCopy.Bulk.ip205a05
slot_rule UserCopy.Bulk.ip205a08
slot_rule UserCopy.Bulk.ip205a0b
slot_rule UserCopy.Bulk.ip205a0d
slot_rule UserCopy.Bulk.ip205a10
slot_rule UserCopy.Bulk.ip205a15
slot_rule UserCopy.Bulk.ip205a1b
slot_rule UserCopy.Bulk.ip205a1e
slot_rule UserCopy.Bulk.ip205a21
slot_rule UserCopy.Bulk.ip205a25
slot_rule UserCopy.Bulk.ip205a28
slot_rule UserCopy.Bulk.ip205a2c
slot_rule UserCopy.Bulk.ip205a36
slot_rule UserCopy.Bulk.ip205a3a
slot_rule UserCopy.Bulk.ip205a3d
slot_rule UserCopy.Bulk.ip205a41
slot_rule UserCopy.Bulk.ip205a44
slot_rule UserCopy.Bulk.ip205a47
slot_rule UserCopy.Bulk.ip205a4c
slot_rule UserCopy.Bulk.ip205a4f
slot_rule UserCopy.Bulk.ip205a52
slot_rule UserCopy.Bulk.ip205a55
slot_rule UserCopy.Bulk.ip2059f0
slot_rule UserCopy.Bulk.ip2059f3
slot_rule UserCopy.Bulk.ip205c2a
slot_rule UserCopy.Bulk.ip205c2d
slot_rule UserCopy.Bulk.ip205c30
slot_rule UserCopy.Bulk.ip205c35
slot_rule UserCopy.Bulk.ip205c38
slot_rule UserCopy.Bulk.ip205c3b
slot_rule UserCopy.Bulk.ip205c3d
slot_rule UserCopy.Bulk.ip205c40
slot_rule UserCopy.Bulk.ip205c45
slot_rule UserCopy.Bulk.ip205c4b
slot_rule UserCopy.Bulk.ip205c4e
slot_rule UserCopy.Bulk.ip205c51
slot_rule UserCopy.Bulk.ip205c55
slot_rule UserCopy.Bulk.ip205c58
slot_rule UserCopy.Bulk.ip205c5c
slot_rule UserCopy.Bulk.ip205c66
slot_rule UserCopy.Bulk.ip205c6a
slot_rule UserCopy.Bulk.ip205c6d
slot_rule UserCopy.Bulk.ip205c71
slot_rule UserCopy.Bulk.ip205c74
slot_rule UserCopy.Bulk.ip205c77
slot_rule UserCopy.Bulk.ip205c7c
slot_rule UserCopy.Bulk.ip205c7f
slot_rule UserCopy.Bulk.ip205c82
slot_rule UserCopy.Bulk.ip205c85
slot_rule UserCopy.Bulk.ip205c20
slot_rule UserCopy.Bulk.ip205c23

namespace UserCopy
open Kernel.Proofs.Direct.UserCopy (CallData)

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

slot_rule UserCopy.Bulk.lookup
slot_rule UserCopy.Bulk.physical
slot_rule UserCopy.Bulk.size
slot_rule UserCopy.Bulk.copyCall
slot_rule UserCopy.Bulk.ToCopy.resume
slot_rule UserCopy.Bulk.advance

end Kernel.Proofs.Direct.SlotModel
