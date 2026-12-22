import Kernel.Proofs.VisitPidCall
import Kernel.Proofs.AssemblyLocalRow
import Kernel.Proofs.VisitRefusal

namespace Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
open NetRun.DenialVisit (PhysicalEntry PhysicalPlan VisitInvariant ServiceVisits DebugProtection
  LocalRow)
open RunGuardCold (ParkLocal)
open RunGuardCold.Fresh (FreshKeepW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n m cost : Nat} {i : Fin 16} {ip r : Addr}

theorem filterCall {p : Addr} (hp : Window 0x62a9c0 22 p) : OutsideCall i p ∧ Inputs p := by
  refine ⟨?_,Driver.Framed.Words.input p (.inr (.inr (.inr (.inr (.inr hp)))))⟩
  have := i.isLt
  unfold Window at hp
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

end Kernel.Proofs.Direct.SlotModel.SysTransition.GetpidRow
