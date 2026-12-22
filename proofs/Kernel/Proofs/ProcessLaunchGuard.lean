import Kernel.Proofs.ProcessLaunchValidate
import Kernel.Proofs.ProcessLaunchPrefix
import Kernel.Proofs.ProcRecoveryColdLoad

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Elf
open Kernel.Proofs.KernelObjects.ElfLoader Registry LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 750000

elf_guard Validate.restoreHeaders
boundary_direction ProcRecovery.Cold.Validate.restoreHeaders
elf_path ProcRecovery.Validate.bootHeaders
elf_guard Load.finishRow
boundary_direction ProcRecovery.Cold.Load.finishRow

namespace High.Load
open Kernel.Proofs.Direct.ProcRecovery.Load

def CopyBody (w : InitialWorld) (D : Addr → Prop) (r : RoleLoader.Role)
    (i : Fin 16) (s src : Addr) (j : Nat) (m : Ram) : Prop :=
  ∀ y : View, CopyHead i s 0 y → Prepared w r i s src j m y.ram →
    PC.High.Guard w D (journal i) (segmentCopyCost m j) y (fun z =>
      CopyExit i s (phMemsz m (phAt j)) y z ∧
      ∀ va : Addr, 0x100000000 ≤ va.toNat → va.toNat < 0x102000000 →
        peek z.ram (physical i va) =
          if (phVa m (phAt j)).toNat ≤ va.toNat ∧
              va.toNat < (phVa m (phAt j)).toNat + (phMemsz m (phAt j)).toNat then
            some (if va.toNat - (phVa m (phAt j)).toNat < (phFilesz m (phAt j)).toNat
              then baByte (r.bytes w) ((phOff m (phAt j)).toNat +
                (va.toNat - (phVa m (phAt j)).toNat)) else 0)
          else peek y.ram (physical i va))

end High.Load

elf_path ProcRecovery.Load.mapLoopKeep
elf_path ProcRecovery.Load.loadRow
elf_path ProcRecovery.Load.selectBytes

end Kernel.Proofs.Direct.ProcRecovery.Cold
