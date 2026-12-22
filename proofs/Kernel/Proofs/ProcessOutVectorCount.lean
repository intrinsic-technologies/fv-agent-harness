import Kernel.Proofs.ProcessOutVectorPlan
import Kernel.Proofs.ProcessOutWriteSeg

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open SlotModel
open SlotModel.VectorIO.Writev (Caller WritevDone)
set_option autoImplicit false

def ScalarCountPlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {i : Fin 16} {s ret : Addr} {k : Nat} {C : Prop} {d : Fin 32} {o : Fin 128},
    EnvValid c6iMetalLayout e → valid w → (C → i ≠ 0) →
    DwordCompare.Write.Source w i s ret (view a) →
    (view a).regs[6] = bump d.val → slotNumber a.cpu.external i d = o.val + 1 →
    (ofKind a.cpu.external o.val = 1 ∨ ofKind a.cpu.external o.val = 2) →
    SlotModel.HighCert.Ready w e a → Trap.Segments a → Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (OutSeg w e sig C (HighCopy.PoolLog w)) n k a
      (fun _ c => (SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (DwordCompare.Write.RawPost w (view a) i s ret) c ∧ Direct.SysTransition.kernelCode c.cpu.CS) ∧
        ((view c).regs[0].msb = false → (view c).regs[0].toNat ≤ 4096))

def VectorCountPlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {i : Fin 16} {t ret : Addr} {j : Nat} {C : Prop} {d : Fin 32} {o : Fin 128},
    EnvValid c6iMetalLayout e → Caller t ret (view a) → VectorIO.Env i t (view a) →
    0x1220070 ≤ t.toNat → (C → i ≠ 0) →
    (view a).regs[6] = bump d.val → slotNumber a.cpu.external i d = o.val + 1 →
    (ofKind a.cpu.external o.val = 1 ∨ ofKind a.cpu.external o.val = 2) →
    SlotModel.HighCert.Ready w e a → Trap.Segments a → Direct.FsRun.RuntimeTables w a.cpu.external →
    DwordCompare.Write.Resources a.cpu.external → Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (OutSeg w e sig C (HighCopy.PoolLog w)) n j a
      (fun _ c => (SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (WritevDone w t ret (view a)) c ∧ Direct.SysTransition.kernelCode c.cpu.CS) ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock)

end Kernel.Proofs.Direct.ProcessOutside
