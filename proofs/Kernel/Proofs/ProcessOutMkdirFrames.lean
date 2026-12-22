import Kernel.Proofs.ProcessOutMkdirClear
import Kernel.Proofs.FamilyPathsAllocation

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.KernelObjects.Ramfs
open SlotModel
open Direct.FsRun.Paths (OtherRecords)
set_option autoImplicit false
set_option maxRecDepth 8192

def ClearFrameTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) : Check :=
  fun j a c o => ClearTick w e sig j a c o ∧ Frame (OtherRecords i) a.cpu.external c.cpu.external

def ClearFrames : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {k i : Nat} {s ret : Addr},
    KernelHandler w e sig → SlotModel.HighCert.Ready w e a → KernelState a →
    SlotModel.Fill.Caller s ret (inodeAddr i) 8296 (view a) →
    0x1220000 ≤ s.toNat → s.toNat + 16 ≤ 0x1240000 →
    Direct.Fill.value (view a) = 0 → 4 ≤ i → i < 256 → inoId (view a).ram i = 0 →
    Resume.PlanCost e sig (ClearFrameTick w e sig i) (Direct.Fill.cost 8296) k a
      (fun _ => SlotModel.HighCert.KernelResult (fun _ => False) w e a
        (Direct.Fill.Post s ret (inodeAddr i) 8296 (view a)))

end Kernel.Proofs.Direct.ProcessOutside
