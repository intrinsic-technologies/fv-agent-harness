import Kernel.Proofs.ProcessOutRemoveRefs

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open Direct.FsRecovery.Inode (Stack cost Exit)
set_option autoImplicit false
set_option maxRecDepth 8192

def PutKeptIntact (m : Ram) (i : Nat) (p : Addr) : Prop :=
  PutKeptRefs m i p ∨ Window 0x222ae0 0x206800 p ∧ inoId m i = 0

def InodePutIntact : Prop :=
  ∀ {x : View} {i words : Nat} {s dest : Addr}, i < 256 → words ≤ 0x40000 →
    RamfsInv words x.ram → Stack s → dest.toNat < 2^30 →
    x.pc = 0x2032e0 → x.regs[4] = s → x.regs[7].setWidth 32 = BitVec.ofNat 32 i →
    memLoad x.ram s 64 = dest →
    Avoid.OtherCert (PutKeptIntact x.ram i) (cost x.ram s x.regs[5] i) x
      (fun z => Exit x s dest i words z ∧ z.ram = SlotModel.FsRecovery.Inode.output x.ram s x.regs[5] i)

end Kernel.Proofs.Direct.ProcessOutside
