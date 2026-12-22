import Kernel.Proofs.ProcessOutWritePlan
import Kernel.Proofs.ProcessOutsideFrames

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open SlotModel
set_option autoImplicit false

def NoFile (m : Ram) (i : Fin 16) (fd : Addr) : Prop :=
  ∀ (d : Fin 32) (k : Fin 128), fd = bump d.val → slotNumber m i d = k.val + 1 →
    ofKind m k.val ≠ 1

def NoFileCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop) : Check :=
  fun k a c o => WriteCheck w e sig C k a c o ∧ InodeTick k a c o

def NoFilePlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {i : Fin 16} {s ret : Addr} {k : Nat} {C : Prop},
    EnvValid c6iMetalLayout e → valid w → (C → i ≠ 0) →
    DwordCompare.Write.Source w i s ret (view a) → NoFile a.cpu.external i (view a).regs[6] →
    SlotModel.HighCert.Ready w e a → Trap.Segments a → Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (NoFileCheck w e sig C) n k a (fun _ c =>
      (SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (DwordCompare.Write.RawPost w (view a) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) ∧ NoFile c.cpu.external i (view a).regs[6])

end Kernel.Proofs.Direct.ProcessOutside
