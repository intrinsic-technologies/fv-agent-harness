import Kernel.Proofs.FamilyForkLocalRefused
import Kernel.Proofs.SlotArchPlan
import Kernel.Proofs.AssemblyVisitLseek

namespace Kernel.Proofs.Direct.RunGuardCold.SysArch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall OutsideCall)
open SlotModel.SysArch (Good Bad)
open SlotModel.ProcessRun (fdBytes)
open Assembly.Slice (UserResources)
open Schedule (procTF_nat OutsideTF)
open NetRun.DenialVisit (PhysicalEntry PhysicalPlan VisitInvariant DebugProtection ServiceVisits
  Transfer transferHeld LocalRow queued_fds queued_driver queued_filter queuedLocal)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j n : Nat} {i v : Fin 16} {ip : Addr}

theorem outer_away {p : Addr} (h : Inputs p ∧ OutsideCall i p)
    (fs : p.toNat < 0x20d210 + 912*i.val + 736 ∨ 0x20d210 + 912*i.val + 744 ≤ p.toNat)
    (st : p.toNat < 0x123ff08 ∨ 0x123ff10 ≤ p.toNat) : OuterKeep i p :=
  outer_of h.1 h.2 fs st

theorem outer_fds (ne : v ≠ i) {p : Addr} (hp : fdBytes v p) : OuterKeep i p := by
  have distinct : v.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have := i.isLt
  have := v.isLt
  have q := queued_fds ne hp
  unfold fdBytes Window at hp
  refine outer_away q ?_ (by omega)
  by_cases lt : i.val ≤ v.val <;> omega

theorem outer_driver {p : Addr} (hp : RunService.DriverWord p) : OuterKeep i p := by
  have rg := hp.range
  have := i.isLt
  exact outer_away (queued_driver hp) (by omega) (by omega)

theorem outer_filter {p : Addr} (hp : Window 0x62a9c0 22 p) : OuterKeep i p := by
  have q : Inputs p ∧ OutsideCall i p := queued_filter hp
  have := i.isLt
  unfold Window at hp
  exact outer_away q (by omega) (by omega)

end Kernel.Proofs.Direct.RunGuardCold.SysArch
