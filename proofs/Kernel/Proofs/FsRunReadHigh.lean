import Kernel.Proofs.FsRunReadResume

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Read
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x y u z : View} {s d ret : Addr} {i k : Nat}

theorem Called.fill_post (c : Called x i k s y 0x206ef0 0 0x20344d u)
    (h : Located x i s ret d k y) (st : Stack s) (dst : Destination x i s d)
    (zero : block x i k = 0) (next : z.pc = 0x20344d) (sp : z.regs[4] = s+16)
    (regs : KeepsRegs [0,1,4] u.regs z.regs)
    (fr : Frame (Direct.HighCopy.outside s (d+bump k) (part x i k)) u.ram z.ram)
    (keep : ∀ p, (peek u.ram p).isSome → (peek z.ram p).isSome)
    (fill : Bytes z.ram (d+bump k).toNat (part x i k) (fun _ => Direct.Fill.value u)) :
    Moved x i s ret d k 0x20344d z :=
  c.complete h st dst next sp (regs.mono (by intro j hj; simp at hj ⊢; omega))
    fr keep (filled_bytes c h zero fill)

end Kernel.Proofs.Direct.SlotModel.FsRun.Read
