import Kernel.Proofs.ProcessDescriptorsKeep
import Kernel.Proofs.SysCallDup2Channels

variable [Kernel.Proofs.NetworkConfig]

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.ProcessView
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber openFile)
open Kernel.Proofs.Direct.FsRun (RuntimeTables number fileKind object)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (Survivors UsedAt NoAllocationOn continuousOn
  file_fields active_used)

variable {a : KernelArtifact} {w : InitialWorld} {t : TraceStates} {k l : Nat}

theorem Fixed.retained (h : Fixed a t k)
    (seen : ∃ u ≤ k, (t u).cpu.CPL = 3) (le : k ≤ l)
    (inside : BlockFrame.Interior t k l)
    (peers : ∀ q j, j ≤ k → j < l → BlockFrame.Guard t q j l → ∀ f,
      ramReadU32 (t l).cpu.external (Transport.fdAddr link q f) =
        ramReadU32 (t k).cpu.external (Transport.fdAddr link q f))
    (rt : RuntimeTables w (t l).cpu.external)
    (files : Survivors (t k).cpu.external (t l).cpu.external)
    (steps : ∀ x, k ≤ x → x < l →
      NoAllocationOn (UsedAt (t l).cpu.external) (t x).cpu.external (t (x+1)).cpu.external)
    (copy : ProcessFiles.Copyable (t l).cpu.external)
    (service : ServiceNoFile.Safe (t l).cpu.external)
    (slots : ∀ (q : Slot) (f : Fin 32), Transport.original link t l q →
      Transport.endpoint q.val f.val ≠ 0 →
      (∀ u, u < l → Call a t q u → ¬ Rebinds (t u) f.val) →
      ramReadU16 (t l).cpu.external (Transport.fdAddr link q f) =
        ramReadU16 (t k).cpu.external (Transport.fdAddr link q f)) :
    Fixed a t l :=
  h.retainedKeep seen le inside peers rt files
    (fun _ small used => continuousOn (U := UsedAt (t l).cpu.external) small used steps used) copy service slots

end Kernel.Proofs.Direct.ProcessDescriptors
