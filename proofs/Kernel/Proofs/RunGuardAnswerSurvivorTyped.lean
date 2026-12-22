import Kernel.Proofs.RunGuardAnswerReclaimTyped
import Kernel.Proofs.AssemblyFamilyPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick CheckedRest familyPoll)
open Schedule (Logged)
open SlotModel (KernelChecked)
open SlotModel.Schedule (ScanFrame ScanReturn roundCost stateWord)
open BootPair (VisitAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z c : PlatformState} {k t cost : Nat} {i : Fin 16} {ret : Addr} {o : StepObs}

theorem rejectLoggedEdges (hit : Logged e sig (KernelChecked w e sig) k x c o) :
    CheckedRest w e sig b k x c o ∧ RunIngress.PairedAll w e sig b k x c o :=
  rejectKernelEdges hit.1.1 hit.1.2.control hit.1.2.safe

end Kernel.Proofs.Direct.RunGuardCold
