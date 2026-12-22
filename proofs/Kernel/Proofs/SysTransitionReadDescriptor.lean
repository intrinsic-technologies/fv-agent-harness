import Kernel.Proofs.SysTransitionReadEntry

set_option maxRecDepth 100000

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read SysRead.in_range
stack_read SysRead.fetch
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open _root_.Kernel.Proofs.Direct.FsRecovery (descriptor_nat descriptor_addr)
open _root_.Kernel.Proofs.Direct.FsRun.BadFd (ebadf)
open _root_.Kernel.Proofs.Direct.SlotModel.SysRead
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned

variable {s ret : Addr} {x y : View} {i : Fin 16} {d : Fin 32}

theorem descriptor (h : SysRead.Caller s ret x) (st : SysRead.Stack s)
    (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val) :
    StackCopy.SCert 12 x (SysRead.Fetched s x (memLoad x.ram (fdAddr lm i d) 16)) := by
  refine StackCopy.SCert.bind (m := 3) (SysRead.enterS h st) ?_
  intro u e
  have small : u.regs[6].toNat < 32 := by
    rw [e.fd,fd,bump,addr_nat (by omega)]
    exact d.isLt
  refine StackCopy.SCert.bind (m := 1)
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.in_range e.pc small) ?_
  rintro v ⟨pc,regs,mem⟩
  refine (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.fetch pc (i := i) (d := d)
    (by rw [regs,e.proc,arg]) (by rw [regs,e.fd,fd])).weaken ?_
  rintro z ⟨next,index,kept,ram⟩
  rw [regs] at kept
  rw [mem,e.mem,h.descriptor st] at index
  refine ⟨next,?_,?_,?_,index,?_,?_,ram.trans (mem.trans e.mem)⟩
  · exact (kept 4 (by decide) (by decide)).trans e.sp
  · exact (kept 0 (by decide) (by decide)).trans e.ax
  · exact (kept 7 (by decide) (by decide)).trans e.proc
  · exact (kept 2 (by decide) (by decide)).trans e.buf
  · exact (kept 1 (by decide) (by decide)).trans e.len

end Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read SysRead.branch
end Kernel.Proofs.Direct.SlotModel.StackCopy
