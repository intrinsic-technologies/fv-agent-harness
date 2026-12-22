import Kernel.Proofs.FsRecoverySysCloseLookup

namespace Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.KernelObjects.FdPipe
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 8192

open Kernel.Proofs.Direct.FsRecovery.Fork (slot_addr flag_addr)
local notation "lm" => KernelLinkMap.pinned
variable {x : View} {i : Fin 16} {d : Fin 32}

theorem extend_fd (d : Fin 32) :
    (BitVec.ofNat 32 d.val).setWidth 64 = BitVec.ofNat 64 d.val := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

structure Cleared (x : View) (i : Fin 16) (d : Fin 32) (y : View) : Prop where
  pc : y.pc = 0x202b10
  ax : y.regs[0] = (Close.handle x.ram i d).setWidth 64
  keep : KeepsRegs [0,1] x.regs y.regs
  ram : y.ram = Close.clear x.ram i d

end Kernel.Proofs.Direct.SlotModel.FsRecovery.SysClose
