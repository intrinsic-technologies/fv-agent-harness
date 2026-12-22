import Kernel.Proofs.LoaderBoundaryJournal
import Kernel.Proofs.HighCertSlotWitness
import Kernel.Proofs.SlotModelKernel
import Kernel.Proofs.LoaderBoundaryCounters

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.LoaderBoundary (LogCert)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
  {b c d : PlatformState} {o r : StepObs} {t : BusCpu} {eff : Effect}
  {x : View} {Q : View → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem beforeStore (h : Issued e b t eff) (safe : NicExec.SafeJournal eff.write.journal) :
    RunMac.BeforeStore e b := by
  refine ⟨.realizes h.uniform.1 h.raw,?_,?_⟩
  · rw [h.log]
    exact fun j v mem => Workspace.code (MacLog.cfg_imm j) (h.allowed.dest mem)
  · rw [h.log]
    exact RunMac.Skip.ofWindows safe

def Guarded (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => KernelChecked w e sig i b c o ∧ RunMac.BeforeStore e (raiseSignal (sig i) b)

end Kernel.Proofs.Direct.SlotModel.LoaderBoundary
