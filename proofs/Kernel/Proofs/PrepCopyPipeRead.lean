import Kernel.Proofs.PrepCopyPipeConsume

namespace Kernel.Proofs.Direct.PrepCopy.Pipe
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.SlotModel.PrepCopyPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure Reading (p : Fin 16) (n : Nat) (x : View) (k : Nat) (y : View) : Prop where
  pc : y.pc = next 0x202610 0x202630 n k
  ax : y.regs[0] = (head x.ram p).setWidth 64
  cx : y.regs[1] = bump k
  count : y.regs[12] = countAddr p
  regs : KeepsRegs [0,1,2,12] x.regs y.regs
  mem : ReadBytes p x.ram k y.ram

structure ReadPost (p : Fin 16) (n : Nat) (x y : View) : Prop where
  pc : y.pc = 0x20263e
  count : y.regs[12] = countAddr p
  dx : y.regs[2] = buf
  cx : y.regs[1] = bump n
  di : y.regs[7] = x.regs[15]
  si : y.regs[6] = x.regs[14]
  regs : KeepsRegs [0,1,2,6,7,12] x.regs y.regs
  frame : Frame (fun q => ¬ Window 0x629980 n q) x.ram y.ram
  copied : ∀ i, i < n → peek y.ram (buf + bump i) =
    some ((peek x.ram (ring p (head x.ram p) i)).getD 0)
  present : ∀ q, (peek x.ram q).isSome → (peek y.ram q).isSome

theorem scratch_ea (i : Nat) : bump i + 0x629980#64 = scratch i := BitVec.add_comm _ _

variable {p : Fin 16} {n k : Nat} {x y : View}

end Kernel.Proofs.Direct.PrepCopy.Pipe
