import Kernel.Proofs.ChildRowSingleSpec
import Kernel.Proofs.ProcessPipeCallReadTrap
import Kernel.Proofs.ProcessRingsRows

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildRow
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel
open Kernel.Proofs.Direct.SlotModel.SysTransition (CodeCheck TameKcR NonRow ParkKeep)
open Kernel.Proofs.Direct.ProcessPipeCall (Response Bounded)
set_option autoImplicit false
set_option maxRecDepth 8192

def WorkerCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (a : PlatformState) : Check := fun t x y o =>
  SingleStep a.cpu.external t x y o ∧
    CodeCheck (fun _ => False) (SlotModel.UserCopy.Bulk.slotStores true 1) w e sig
      (TameKcR True (NonRow ParkKeep) e sig) t x y o

def WorkerPlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {p : Fin 16} {sp ret : Addr} {u : Nat} {a : PlatformState} {o : Fin 128},
    EnvValid c6iMetalLayout e → SlotModel.HighCert.Ready w e a → Trap.Segments a →
    SysRead.Caller sp ret (view a) → SysRead.Stack sp →
    SysRead.Resident a.cpu.external 1 →
    (view a).regs[7] = Transport.proc KernelLinkMap.pinned 1 → ret ≠ 0x202520 →
    Direct.SysTransition.kernelCode a.cpu.CS →
    SysRead.Used 1 (view a) o → SysRead.tag a.cpu.external o = 3 →
    (SysRead.object a.cpu.external o).toNat = p.val →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (WorkerCheck w e sig a) n u a
      (fun _ c => SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (fun y => SysRead.Post 1 sp ret (view a) y ∧ Response 1 p sp ret (view a) y ∧
          Bounded a.cpu.GPR[1] y.regs[0]) c ∧ Direct.SysTransition.kernelCode c.cpu.CS)

end Kernel.Proofs.Direct.ChildRow
