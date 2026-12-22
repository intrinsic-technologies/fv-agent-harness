import Kernel.Proofs.ProcessPipeVectorRows
import Kernel.Proofs.ChildVectorRead

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector.Rows
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.VectorIO
set_option autoImplicit false
set_option maxRecDepth 8192

def Checks (withSource : Bool) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (C : Prop) (J : Addr → UInt8 → Prop)
    (i : Fin 16) (x : View) (_write : Bool) (j : Nat) (a : PlatformState) : Check :=
  if withSource then fun t y z o =>
    CheckedRows w e sig C J j a t y z o ∧ ChildVector.ReadSource i x t y z o
  else CheckedRows w e sig C J j a

def Scalar (withSource : Bool) : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {i : Fin 16} {s ret : Addr} {j : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    (C → i ≠ 0) → SlotModel.SysRead.Caller s ret (view a) → SlotModel.SysRead.Stack s →
    SlotModel.SysRead.Resident a.cpu.external i → SlotModel.SysRead.Files w a.cpu.external →
    (view a).regs[7] = Transport.proc KernelLinkMap.pinned i → ret ≠ 0x202520 →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (Checks withSource w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) i (view a) false j a) n j a
      (fun _ c => SlotModel.HighCert.TrapResult NoDev w e a (SlotModel.SysRead.Post i s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

def Read (withSource : Bool) : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {i : Fin 16} {s ret : Addr} {j : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → Caller s ret (view a) → Env i s (view a) →
    (C → i ≠ 0) → SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    FsRun.RuntimeTables w a.cpu.external → HighCopy.PoolBacked a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (Checks withSource w e sig C (SlotModel.UserCopy.Bulk.slotStores true i) i (view a) false j a) n j a
      (fun _ c => SlotModel.HighCert.TrapResult NoDev w e a (ReadvDoneS w s ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

theorem source (runs : Read true) : ChildVector.ReadPlan := by
  intro w e sig i sp ret u a he call env ready seg tabs pool kc
  obtain ⟨n,pos,plan⟩ := runs (sig := sig) (C := False) (j := u)
    he call env (fun h => h.elim) ready seg tabs pool kc
  refine ⟨n,pos,plan.map ?_⟩
  intro t y z o _ hit
  change CheckedRows _ _ _ _ _ _ _ t y z o ∧ ChildVector.ReadSource i (view a) t y z o at hit
  exact hit.2

end Kernel.Proofs.Direct.ProcessPipeVector.Rows
