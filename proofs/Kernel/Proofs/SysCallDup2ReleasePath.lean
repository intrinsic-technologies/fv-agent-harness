import Kernel.Proofs.SysCallDup2EmptyPath
import Kernel.Proofs.SysCallDup2Live
import Kernel.Proofs.FsRecoveryPutFiles

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Helpers X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open Kernel.Proofs.Direct.FsRun (Balanced)
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll ReleaseP Room putCost putMemory
  PutEffect)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file flags Stack Caller slot_nat
  flag_nat)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {x y : View} {p : Fin 16} {ret : Addr} {words : Nat} {m : Ram} {s : Addr}

theorem put_keep (low : 0x1220000 ≤ s.toNat) {d : Addr} (small : d.toNat < 32)
    (m : Ram) (a : BitVec 16) (b : BitVec 8) :
    Frame (Window s.toNat 48) m (Fcntl.put m p d a b) := by
  have addr := slot_nat p small
  have flag := flag_nat p small
  have hp := p.isLt
  unfold Fcntl.put
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (.refl _) (by omega) ?_) (by omega) ?_
  · intro q hq lo up
    unfold Window at hq
    omega
  · intro q hq lo up
    unfold Window at hq
    omega

def targetIndex (x : View) (p : Fin 16) (occ : file x.ram p x.regs[2] ≠ 0)
    (bound : (file x.ram p x.regs[2]).toNat ≤ 128) : Fin 128 :=
  ⟨(file x.ram p x.regs[2]).toNat - 1,by
    have nz : (file x.ram p x.regs[2]).toNat ≠ 0 := fun h => occ (BitVec.eq_of_toNat_eq h)
    omega⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
