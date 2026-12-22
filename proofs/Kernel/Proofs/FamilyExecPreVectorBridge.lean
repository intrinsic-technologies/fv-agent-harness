import Kernel.Proofs.AssemblyExecLookupPlan
import Kernel.Proofs.FamilyExecPreVectorData

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def VectorOut (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (rs : Direct.ProcessRun.Regs)
    (m : Ram) (n : Nat) : Resume.Post := fun _ c =>
  Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
  ∃ y, Direct.Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external ∧
    ((∃ v, AtRefusal rs v y ∧ v ≠ KernelObjects.Dispatch.kBlock ∧ Frame PreKept (execStack rs m) y.ram) ∨
    ∃ r, n < 256 ∧ n ≠ 2 ∧ AtSource rs r y ∧ memLoad r 0x123fedc 32 = BitVec.ofNat 32 n ∧
      ExecArgs r ∧ SavedFrame rs r ∧ Frame PreKept (execStack rs m) r)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a : PlatformState} {k n : Nat} {i : Fin 16} {rs : Direct.ProcessRun.Regs}
  {m t : Ram} {z : View}

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
