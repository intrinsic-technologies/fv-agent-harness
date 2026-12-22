import Kernel.Proofs.ProcessOutWriteTargets
import Kernel.Proofs.ProcessOutWriteSeg
import Kernel.Proofs.FamilyVectorIOWriteInner

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel
set_option autoImplicit false

def WriteCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop) : Check :=
  fun k a c o => OutSeg w e sig C (HighCopy.PoolLog w) k a c o ∧
    ProcessFiles.Update a.cpu.external c.cpu.external

def WritePlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {i : Fin 16} {s ret : Addr} {k : Nat} {C : Prop},
    EnvValid c6iMetalLayout e → valid w → (C → i ≠ 0) →
    DwordCompare.Write.Source w i s ret (view a) → WriteTargets a.cpu.external i →
    SlotModel.HighCert.Ready w e a → Trap.Segments a → Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (WriteCheck w e sig C) n k a (fun _ c =>
      (SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (DwordCompare.Write.RawPost w (view a) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) ∧ WriteTargets c.cpu.external i)

end Kernel.Proofs.Direct.ProcessOutside
