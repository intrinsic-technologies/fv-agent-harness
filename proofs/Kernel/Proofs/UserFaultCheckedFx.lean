import Kernel.Spec.Execution

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 330000
set_option pp.structureInstances false

theorem raised_segments (x : Option AsyncSignal) (a : PlatformState) :
    (raiseSignal x a).cpu.CS = a.cpu.CS ∧ (raiseSignal x a).cpu.SS = a.cpu.SS := by
  rcases x with _ | (_ | _) <;> exact ⟨rfl,rfl⟩

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
