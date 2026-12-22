import Kernel.Proofs.UserCopyRunStrComplete
import Kernel.Proofs.UserCopyRunSlotStrSites
import Kernel.Proofs.UserMapRunSlotVa

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

namespace UserCopy.Str
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Direct.UserCopy.Str (Bounds)
structure Caller (i : Fin 16) (s ret : Addr) (x : View) : Prop extends Bounds i s x where
  pc : x.pc = 0x205db0
  sp : x.regs[4] = s+56
  area : Inside Workspace s 64
  fetch : memLoad x.ram (s+56) 64 = ret
  target : ret.toNat < 2^30
  proc : x.regs[7] = Transport.proc .pinned i
  output : Inside Workspace x.regs[6] x.regs[1].toNat

end UserCopy.Str

slot_rule UserCopy.Str.translate
slot_rule UserCopy.Str.Caller.enter
slot_rule UserCopy.Str.Caller.returned
slot_rule UserCopy.Str.Running.locate
slot_rule UserCopy.Str.Located.miss
slot_rule UserCopy.Str.Located.copy
slot_rule UserCopy.Str.Written.nul
slot_rule UserCopy.Str.Written.advance
slot_rule UserCopy.Str.Written.full
slot_rule UserCopy.Str.Written.more
slot_rule UserCopy.Str.Empty.post
slot_rule UserCopy.Str.loop
slot_rule UserCopy.Str.copy_str_from_user

end Kernel.Proofs.Direct.SlotModel
