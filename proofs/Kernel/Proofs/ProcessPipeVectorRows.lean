import Kernel.Proofs.ChildRowStep
import Kernel.Proofs.FamilyVectorIOStrongTop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector.Rows
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.VectorIO
set_option autoImplicit false
set_option maxRecDepth 8192

abbrev CheckedRows (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop)
    (J : Addr → UInt8 → Prop) (j : Nat) (a : PlatformState) : Check := fun t y z o =>
  SegCheck w e sig C J j a t y z o ∧ ChildRow.LocalRowEdge w e sig j a t y z o

def ScalarPlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {i : Fin 16} {s ret : Addr} {j : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    (C → i ≠ 0) → SlotModel.SysRead.Caller s ret (view a) → SlotModel.SysRead.Stack s →
    SlotModel.SysRead.Resident a.cpu.external i → SlotModel.SysRead.Files w a.cpu.external →
    (view a).regs[7] = Transport.proc KernelLinkMap.pinned i → ret ≠ 0x202520 →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (CheckedRows w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) j a) n j a
      (fun _ c => SlotModel.HighCert.TrapResult NoDev w e a (SlotModel.SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

def ReadPlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {i : Fin 16} {s ret : Addr} {j : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → Caller s ret (view a) → Env i s (view a) →
    (C → i ≠ 0) → SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    FsRun.RuntimeTables w a.cpu.external → HighCopy.PoolBacked a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (CheckedRows w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) j a) n j a
      (fun _ c => SlotModel.HighCert.TrapResult NoDev w e a (ReadvDoneS w s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

end Kernel.Proofs.Direct.ProcessPipeVector.Rows
