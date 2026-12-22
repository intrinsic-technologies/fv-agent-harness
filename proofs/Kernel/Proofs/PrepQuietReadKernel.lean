import Kernel.Proofs.PrepQuietReadPipe
import Kernel.Proofs.PrepQuietReadAccess

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)
local notation "lm" => KernelLinkMap.pinned

def offset (m : Ram) (j : Fin 128) := memLoad m (openFileAddr lm j.val + 16) 64

structure FileCall (s : Addr) (j : Fin 128) (x y : View) : Prop where
  pc : y.pc = 0x203380
  sp : y.regs[4] = s-8
  inode : y.regs[7].setWidth 32 = object x.ram j
  off : y.regs[6] = offset x.ram j
  dst : y.regs[2] = buf
  size : y.regs[1] = x.regs[3]
  ptr : y.regs[12] = openFileAddr lm j.val
  va : y.regs[14] = x.regs[14]
  proc : y.regs[15] = x.regs[15]
  mem : y.ram = memStore x.ram (s-8) 0x2026d1#64

variable {s : Addr} {j : Fin 128} {x y : View}

theorem FileCall.target (h : FileCall s j x y) : memLoad y.ram (s-8) 64 = 0x2026d1 := by
  rw [h.mem,read_back _ _ _ (by decide) (by decide)]
  rfl

theorem FileCall.frame (h : FileCall s j x y) (st : Stack s) :
    Frame (fun p => ¬ Window (s.toNat-8) 8 p) x.ram y.ram := by
  rw [h.mem]
  exact st.push_frame _ _

end Kernel.Proofs.Direct.SlotModel.SysRead
