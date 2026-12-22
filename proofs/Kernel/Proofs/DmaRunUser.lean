import Kernel.Proofs.DmaRunHardware
import Kernel.Proofs.MacLogState
import Kernel.Proofs.DmaRunHistory
import Kernel.Proofs.NetRunDestroyHistory
import Kernel.Proofs.UserRunFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open RunSecurity Kernel.Spec.PageTable Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b c : PlatformState}
  {k : Nat} {t : BusCpu} {i : Fin 16} {s : TraceStates} {o : TraceEvents} {I : Invariant}

theorem History.first (_first : Kernel.Proofs.Checked.FirstUser s k) (idle : BootIdle (s k).nic.dev)
    (controller : Hardware (s k).nic.dev ∨
      ((s k).nic.dev.ctrl.groups = 0 ∧ (s k).nic.dev.ctrl.pendingEvents = []))
    (prior : PriorTx o k (s k).nic.dev.ctrl.txCompleted)
    (paid : EventBudget (s k).nic.dev) :
    History s o k ∧ EgressRun.UserDebt w s o k (s k) := by
  have admin : AdminHistory s o k := NetRun.Destroy.History.empty idle.admin
  refine ⟨⟨idle.read,?_,?_,admin,prior⟩,EgressRun.UserDebt.idle idle.tail idle.pending⟩
  · rcases controller with ⟨_,_,_,_,_,_,_,_,_,_,groups,_⟩ | ⟨groups,_⟩ <;> exact groups
  · intro live
    obtain ⟨_,_,_,_,_,_,_,_,_,disabled,_⟩ := controller.resolve_right fun h => live h.2
    exact ⟨disabled,paid⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem user_flag (hw : valid w) (wr : Writes w awsInterruptProfile sig k c i t) :
    ramReadU32 t.external.ram KernelLinkMap.pinned.nicOnlineFlag =
      ramReadU32 c.cpu.external KernelLinkMap.pinned.nicOnlineFlag := by
  have code : ∀ j : Fin 4, c6iMetalLayout.kernelCode.contains (MacLog.flagAddr j) := by decide
  apply MacLog.flag_frame
  intro j
  have stable : UserRun.Stable i (MacLog.flagAddr j) := .inl (code j)
  exact UserRun.cpu_frame wr _ (UserRun.stable_away hw stable).1

end Kernel.Proofs.Direct.DmaRun
