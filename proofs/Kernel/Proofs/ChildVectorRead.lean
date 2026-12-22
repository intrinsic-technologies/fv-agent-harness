import Kernel.Proofs.ChildRow
import Kernel.Proofs.ProcessPipeCall
import Kernel.Proofs.FamilyVectorIOStrongTop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildVector
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind ofObj)
open Kernel.Proofs.Direct.SlotModel.VectorIO
set_option autoImplicit false
set_option maxRecDepth 8192

def selected16 (m : Ram) (i : Fin 16) (fd : Addr) (p : Fin 16) (write : Bool) : Prop :=
  ∃ (d : Fin 32) (o : Fin 128), fd = bump d.val ∧
    slotNumber m i d = o.val+1 ∧ ofKind m o.val = (if write then 4 else 3) ∧
    (ofObj m o.val).toNat = p.val

def ReadSource (i : Fin 16) (x : View) : Check := fun t a c _ =>
  ∀ s : TraceStates, s t = a → s (t+1) = c →
    ∀ p : Fin 16, ChildRow.word s p (t+1) 16 ≠ ChildRow.word s p t 16 →
      ChildRow.word s p (t+1) 16 < ChildRow.word s p t 16 ∧
        selected16 x.ram i x.regs[6] p false

def ReadPlan : Prop :=
  ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {i : Fin 16} {sp ret : Addr} {u : Nat} {a : PlatformState},
    EnvValid c6iMetalLayout e → Caller sp ret (view a) → Env i sp (view a) →
    SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    FsRun.RuntimeTables w a.cpu.external → HighCopy.PoolBacked a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (ReadSource i (view a)) n u a
      (fun _ c => SlotModel.HighCert.TrapResult NoDev w e a (ReadvDoneS w sp ret (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS)

end Kernel.Proofs.Direct.ChildVector
