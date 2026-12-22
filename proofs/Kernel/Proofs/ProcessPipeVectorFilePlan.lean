import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.FamilyVectorIOFreshWrite
import Kernel.Proofs.ProcessFilesScalarInput

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open SlotModel.VectorIO.Writev (Caller)
set_option autoImplicit false

abbrev FileReport := InitialWorld → PlatformEnv → SignalSchedule → Fin 16 → Fin 128 →
  Nat → PlatformState → Nat → PlatformState → Prop

def FilePlan (R : FileReport) : Prop :=
  ∀ {w e sig i} {d : Fin 32} {o : Fin 128} {k a}, EnvValid c6iMetalLayout e →
    Caller 0x123fda0 0x200cae (view a) → SlotModel.VectorIO.Env i 0x123fda0 (view a) →
    (view a).regs[6] = bump d.val →
    slotNumber a.cpu.external i d = o.val + 1 →
    (ofKind a.cpu.external o.val = 1 ∨ ofKind a.cpu.external o.val = 2) →
    SlotModel.HighCert.Ready w e a → SlotModel.Trap.Segments a →
    FsRun.RuntimeTables w a.cpu.external → SlotModel.DwordCompare.Write.Resources a.cpu.external →
    Direct.SysTransition.kernelCode a.cpu.CS →
    ∃ m, Resume.PlanCost e sig (ProcessFiles.Prior (fun _ _ _ _ => True)) m k a
      (fun t c => c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae ∧
        (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ R w e sig i o k a t c)

def FileApplied (R : FileReport) : Prop :=
  ∀ {w e sig b j i n ip t o u}, PhysicalEntry LiveQueueVisits w e sig b j i →
    SlotModel.SysTransition.IssuedCall w e sig b j i n ip →
    let s := traceWith e sig b
    (regRax (s j).cpu).toNat = 3 → ProcessView.Files.File (s j) i (s j).cpu.GPR[7].toNat o u →
    ProcessView.Files.Applied s j t →
    (view (s t)).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧
    ∃ k a, ProcessFiles.Arrived w e sig b j i ip 3 k a ∧ R w e sig i o k a t (s t)

def FileBridge : Prop := ∀ {R : FileReport}, FilePlan R → FileApplied R

end Kernel.Proofs.Direct.ProcessPipeVector
