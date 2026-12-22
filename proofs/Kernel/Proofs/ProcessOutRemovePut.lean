import Kernel.Proofs.ProcessOutsideRows
import Kernel.Proofs.FamilyPathsRemovePut

namespace Kernel.Proofs.Direct.ProcessOutside
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.Registry.PC
open NetRun.DenialVisit (Widen)
open Direct.FsRecovery.Inode (Stack cost Exit)
set_option autoImplicit false
set_option maxRecDepth 8192

def PutKept (m : Ram) (i : Nat) (p : Addr) : Prop :=
  Widen Journal.kept p ∨ Window 0x222ae0 0x206800 p ∧
    (¬ Window (inodeAddr i).toNat 8296 p ∨ Window ((inodeAddr i).toNat + 28) 4 p ∨
      inoNlink m i ≠ 0 ∨ i = 0)

def InodePut : Prop :=
  ∀ {x : View} {i words : Nat} {s dest : Addr}, i < 256 → words ≤ 0x40000 →
    RamfsInv words x.ram → Stack s → dest.toNat < 2^30 →
    x.pc = 0x2032e0 → x.regs[4] = s → x.regs[7].setWidth 32 = BitVec.ofNat 32 i →
    memLoad x.ram s 64 = dest →
    Avoid.OtherCert (PutKept x.ram i) (cost x.ram s x.regs[5] i) x
      (fun z => Exit x s dest i words z ∧ z.ram = SlotModel.FsRecovery.Inode.output x.ram s x.regs[5] i)

end Kernel.Proofs.Direct.ProcessOutside
