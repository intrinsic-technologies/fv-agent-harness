import Kernel.Proofs.AssemblySliceEmptyPoll
import Kernel.Proofs.AssemblySliceFaultDecision
import Kernel.Proofs.AssemblySliceLayoutReturn

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here)
open Assembly.Slice (LaterUser CheckedTick Costed)
open Kernel.Proofs.Direct.SlotModel.Schedule (stateWord IdlePoll)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ControlStep)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (Resources)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y c : PlatformState} {k cost t : Nat} {i : Fin 16} {o : StepObs}

theorem FaultDecision.vacant (h : FaultDecision w e sig b k x y i cost t c)
    (hb : Booted pin w e b)
    (last : ∀ v, v ≠ i → ¬ Transport.live ProcessRun.lm x v) : Vacant w e sig b t c := by
  refine ⟨hb,h.ctx,h.cr3,h.root,?_,h.registered,h.covered,h.actual,h.edges⟩
  intro v
  have dead : ¬ (stateWord c.cpu.external v = 1 ∨ stateWord c.cpu.external v = 2) := by
    intro active
    obtain ⟨ne,live⟩ := (h.live v).mp
      ((SlotModel.ProcessRun.Orphan.frame_live (c := c) (.refl _) v).mpr active)
    exact last v ne live
  exact ⟨fun h => dead (.inr h),fun h => dead (.inl h)⟩

end Kernel.Proofs.Direct.RunGuardCold
