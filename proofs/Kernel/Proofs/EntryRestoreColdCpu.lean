import Kernel.Proofs.KeyWipeBridgeSteps
import Kernel.Proofs.SlotModelKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Handoff
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open KeyHandoff (WipeCpu)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i k : Nat} {o : StepObs}

theorem replayCpu (he : EnvValid c6iMetalLayout e) (edge : Edge e sig i a c o)
    (check : BootPair.ReplayCheck w e (raiseSignal (sig i) a)) : WipeCpu a.cpu c.cpu := by
  refine (WipeCpu.raise a (sig i)).trans ?_
  cases check with
  | issue proof =>
    obtain ⟨_,site,g⟩ := proof.site
    obtain ⟨_,_,step,actual⟩ := Verified.issue site.checked proof.boundary proof.clear site.bytes g
    rw [SlotModel.stepCpu edge step]
    exact .fixed actual.fixed
  | enter ready ctx pending =>
    rw [SlotModel.stepCpu edge (Nmi.uniform_enter ready ctx pending).1]
    exact ⟨fun sys => sys.transfer ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | leave paused =>
    rw [SlotModel.stepCpu edge (Nmi.uniform_leave paused he).1]
    exact ⟨fun sys => sys.transfer ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Kernel.Proofs.Direct.EntryRestore.Handoff
