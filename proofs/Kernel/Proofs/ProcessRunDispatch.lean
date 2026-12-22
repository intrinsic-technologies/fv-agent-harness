import Kernel.Proofs.ProcessRunArchSlot
import Kernel.Proofs.SysTransitionAbi
import Kernel.Proofs.ProcessRunFrame

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {i : Fin 16} {x y z : View} {n : Nat} {s : TraceStates} {k : Nat}

structure Called (i : Fin 16) (x : View) (n : Nat) (y : View) : Prop extends
    SysTransition.Handler x n 0x200cae y where
  caller : y.regs[7] = entryAddr i
  sp : y.regs[4] = 0x123ff18
  ret : memLoad y.ram 0x123ff18 64 = 0x200cae
  roles : Frame RoleBytes x.ram y.ram

theorem Called.read (h : Called i x n y) {off : Nat} (lo : 688 ≤ off) (hi : off ≤ 712) :
    memLoad y.ram (fieldAddr i off) 32 = memLoad x.ram (fieldAddr i off) 32 :=
  h.roles.load (role_inside i lo hi)

theorem Called.kept (h : Called i x n y) (regs : KeepsRegs [0,4] y.regs z.regs) :
    KeepsRegs [0,1,2,4,6,8,9] x.regs z.regs :=
  (h.keep.mono (d := [0,1,2,4,6,8,9]) (by intro j hj; simp at hj ⊢; omega)).trans
    (regs.mono (by intro j hj; simp at hj ⊢; omega))

end Kernel.Proofs.Direct.SlotModel.ProcessRun
