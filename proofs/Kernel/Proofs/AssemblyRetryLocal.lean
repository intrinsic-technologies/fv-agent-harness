import Kernel.Proofs.RunGuardPhysicalReclaimEndpoint
import Kernel.Proofs.AssemblyServiceDispatch
import Kernel.Proofs.FamilyWait4SlotPhysical

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (VisitInvariant AtCut WaitSlotAt ServiceCut)
open Kernel.Proofs.Direct.RunGuardCold (ParkHandler ParkReturn PhysicalParkTick)
open Kernel.Proofs.Direct.SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

open Kernel.Proofs.Direct.NetRun.DenialVisit (ServiceParent)
open Kernel.Proofs.Direct.RunGuardCold (RankedVisitInputs ReapMemory ReapStable)

structure RetryMemory (a y : PlatformState) : Prop where
  kept : ReapMemory a.cpu.external y.cpu.external
  parent : ServiceParent a.cpu.external → ServiceParent y.cpu.external

theorem RetryMemory.ofFrame {a y : PlatformState}
    (fr : Frame ReapStable a.cpu.external y.cpu.external) : RetryMemory a y :=
  ⟨.ofFrame fr,fun old => old.frame (fr.mono fun _ hp => .inr (.inl hp))⟩

theorem RetryMemory.ranked [Kernel.Proofs.NetworkConfig] {w e sig b u ret idle first n flag k x j a nr m l y}
    (p : ParkHandler w e sig b u ret idle first n flag k x j a)
    (h : ParkReturn w e sig b u ret idle flag nr j a m l y)
    (mem : RetryMemory a y) (ready : RankedVisitInputs a) : RankedVisitInputs y := by
  have ep := mem.kept.endpoint p.facts.boot p.facts.actual
    (h.history.map fun _ _ _ _ _ hit => hit.2.2.2.2.1)
  exact ⟨ep.dormant ready.dormant,ep.template ready.template⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
