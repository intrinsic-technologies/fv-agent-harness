import Kernel.Proofs.FsSyscallOpenCreate
import Kernel.Proofs.FamilyPathsRemovePermission

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Registry.PC.Avoid (OtherCert)
open Paths (callerUid)
open Paths.Remove (deniedMask)
set_option autoImplicit false

def ParentTest : Prop :=
  ∀ {K : Addr → Prop} {x : View} {d : Nat}, d < 256 → ∀ {p : Fin 16},
    x.pc = 0x203d7c → x.regs[6] = BitVec.ofNat 64 (8296*d) →
    x.regs[14] = Direct.ProcessRun.entryAddr p →
    OtherCert K 10 x (fun y => (y.pc = 0x203efe ∨ y.pc = 0x203dae) ∧
      y.regs[0] = 0xfffffffffffffff3 ∧ KeepsRegs [0,1,8] x.regs y.regs ∧ y.ram = x.ram ∧
      y.regs[1].setWidth 32 = callerUid p x.ram ∧
      (y.pc = 0x203dae → deniedMask p x.ram d &&& 3 = 0))

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect
