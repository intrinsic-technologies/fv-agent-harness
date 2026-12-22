import Kernel.Proofs.UserCopyBoundary
import Kernel.Proofs.UserCopyRunSlotComplete

namespace Kernel.Proofs.Direct.CopyGuard
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192

inductive Entry (i : Fin 16) (x : View) : Prop where
  | bulk {m : Ram} {wr : Bool} {va len s ret : Addr}
      (req : SlotModel.UserCopy.Bulk.Request m wr i va len s ret x)
      (buf : len ≠ 0 → Direct.UserCopy.Access.result m wr i va len = 0 →
        ∃ q, Direct.UserCopy.Bulk.Buffers SlotModel.HighCert.Writable (fun _ => False) wr i
          (Direct.UserCopy.Bulk.user (!wr) x) q len s x.ram ∧
          (wr = false → q = x.regs[6] ∧ Target x.regs[4] q len)) : Entry i x
  | string {s ret : Addr} (req : SlotModel.UserCopy.Str.Caller i s ret x)
      (dest : Target x.regs[4] x.regs[6] x.regs[1]) : Entry i x

end Kernel.Proofs.Direct.CopyGuard
