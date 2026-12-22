import Kernel.Proofs.ProcessOutsideFrames
import Kernel.Proofs.FamilyVectorIOReadParkServiceAccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel
set_option autoImplicit false

def Fields (p : Addr) : Prop :=
  Direct.FsRun.Metadata p ∨ (∃ i : Fin 16, Window (0x20d210 + 912*i.val + 776) 128 p) ∨
    (∃ j : Fin 128, Window (0x211d60 + 24*j.val) 12 p)

def Tick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (C : Prop) (i : Fin 16) :
    Check := fun k a c o =>
  SlotModel.SysTransition.CodeCheck (fun _ => False) (SlotModel.UserCopy.Bulk.slotStores true i) w e sig
    (SlotModel.SysTransition.WithRx (SlotModel.SysTransition.TameKcS C
      (SlotModel.SysTransition.NonRow SlotModel.SysTransition.PhysKeep0) (fun _ => False)
      (SlotModel.UserCopy.Bulk.slotStores true i) w e sig)) k a c o ∧
  KeptTick Fields k a c o

def ScalarPlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {a : PlatformState} {ret s : Addr} {j : Nat} {i : Fin 16},
    EnvValid c6iMetalLayout e → SlotModel.HighCert.Ready w e a → Trap.Segments a → (C → i ≠ 0) →
    SysRead.Caller s ret (view a) → SysRead.Stack s → SysRead.Resident a.cpu.external i →
    SysRead.Files w a.cpu.external → (view a).regs[7] = Transport.proc KernelLinkMap.pinned i →
    ret ≠ 0x202520 → Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (Tick w e sig C i) n j a (fun _ c =>
      SlotModel.HighCert.TrapResult (fun _ => False) w e a (SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

def VectorPlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {i : Fin 16} {t ret : Addr} {j : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → VectorIO.Caller t ret (view a) → VectorIO.Env i t (view a) →
    (C → i ≠ 0) → SlotModel.HighCert.Ready w e a → Trap.Segments a →
    Direct.FsRun.RuntimeTables w a.cpu.external → Direct.HighCopy.PoolBacked a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (Tick w e sig C i) n j a (fun _ c =>
      SlotModel.HighCert.TrapResult VectorIO.NoDev w e a (VectorIO.ReadvDoneS w t ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof.Read
