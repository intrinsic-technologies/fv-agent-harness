import Kernel.Proofs.ProcessOutWriteNoFile
import Kernel.Proofs.FamilyVectorIOWriteTop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel
open SlotModel.VectorIO.Writev (Caller WritevDone)
set_option autoImplicit false

def VectorNoFilePlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {i : Fin 16} {t ret : Addr} {j : Nat} {C : Prop},
    EnvValid c6iMetalLayout e → Caller t ret (view a) → VectorIO.Env i t (view a) →
    0x1220070 ≤ t.toNat → (C → i ≠ 0) → NoFile a.cpu.external i (view a).regs[6] →
    SlotModel.HighCert.Ready w e a → Trap.Segments a → Direct.FsRun.RuntimeTables w a.cpu.external →
    DwordCompare.Write.Resources a.cpu.external → Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (NoFileCheck w e sig C) n j a (fun _ c =>
      SlotModel.HighCert.TrapResult (fun _ => False) w e a (WritevDone w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

end Kernel.Proofs.Direct.ProcessOutside
