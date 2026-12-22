import Kernel.Proofs.AssemblySliceCost
import Kernel.Proofs.SysTransitionInvalidPlan
import Kernel.Proofs.RegistryPCJournalPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Assembly.Slice (CheckedTick)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {model b a : PlatformState} {i : Fin 16} {x : View} {Q : View → Prop} {ret : Addr}

def ControlledKernel (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun j c d o => KernelChecked w e sig j c d o ∧ RunControl c

theorem ControlledKernel.checked {j : Nat} {c d : PlatformState} {o : StepObs}
    (h : ControlledKernel w e sig j c d o) (model : PlatformState) :
    CheckedTick w e sig model j c d o :=
  ⟨⟨h.1.priv.1,h.2,h.1.run,h.1.modelReplay,.inl h.1.live.uart⟩,
    KeyHandoff.kernel_checked h.1⟩

theorem KernelCursor.atIssue (cur : KernelCursor w e b Q n k a) (more : n ≠ 0) :
    inText a.cpu.RIP := by
  obtain ⟨_,_,_,_,_,proof,mt⟩ := cur
  cases proof with
  | done => exact (more rfl).elim
  | @issue _ _ _ pc _ site hpc _ _ =>
    have eq : a.cpu.RIP = pc := mt.pc.trans hpc
    rw [eq]
    exact site.bytes.1

namespace SysTransition

end SysTransition
end Kernel.Proofs.Direct.SlotModel
