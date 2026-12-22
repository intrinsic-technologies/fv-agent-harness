import Kernel.Proofs.ProcessOutVectorPlan
import Kernel.Proofs.ProcessOutWriteSeg

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs (RamfsInv)
open SlotModel
open SlotModel.VectorIO.Writev (Caller WritevDone)
set_option autoImplicit false

def ScalarMoves (M : Ram → Ram → Prop) : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {i : Fin 16} {s ret : Addr} {k : Nat} {C : Prop},
    EnvValid c6iMetalLayout e → valid w → (C → i ≠ 0) →
    DwordCompare.Write.Source w i s ret (view a) →
    SlotModel.HighCert.Ready w e a → Trap.Segments a → Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (OutSeg w e sig C (HighCopy.PoolLog w)) n k a
      (fun _ c => (SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (DwordCompare.Write.RawPost w (view a) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) ∧ M a.cpu.external c.cpu.external)

def VectorMoves (P : Ram → Prop) : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
    {i : Fin 16} {t ret : Addr} {j : Nat} {C : Prop},
    EnvValid c6iMetalLayout e → Caller t ret (view a) → VectorIO.Env i t (view a) →
    0x1220070 ≤ t.toNat → (C → i ≠ 0) →
    SlotModel.HighCert.Ready w e a → Trap.Segments a → Direct.FsRun.RuntimeTables w a.cpu.external →
    DwordCompare.Write.Resources a.cpu.external → Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (OutSeg w e sig C (HighCopy.PoolLog w)) n j a
      (fun _ c => (SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (WritevDone w t ret (view a)) c ∧ Direct.SysTransition.kernelCode c.cpu.CS) ∧
        (P a.cpu.external → P c.cpu.external))

def LiftMoves (M : Ram → Ram → Prop) (P : Ram → Prop) : Prop :=
  ScalarMoves M →
  (∀ {m n : Ram}, Frame Direct.FsRun.Metadata m n → P m → P n) →
  (∀ {m n : Ram}, P m → RamfsInv Direct.FsRun.poolWords m → M m n → P n) →
  VectorMoves P

end Kernel.Proofs.Direct.ProcessOutside
