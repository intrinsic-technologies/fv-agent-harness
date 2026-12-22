import Kernel.Proofs.SysTransitionQueued
import Kernel.Proofs.TrapLandingPriority
import Kernel.Proofs.SysTransitionDelivery

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug (Physical fullPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j n m : Nat} {b c d : PlatformState} {i : Fin 16} {ip r : Addr} {o : StepObs}

theorem IssuedCall.entry (h : IssuedCall w e sig b j i n ip) :
    ∃ cost, (cost = 0 ∨ cost = 13) ∧
      Resume.PlanCost e sig (Physical w e sig) cost (j+1) (traceWith e sig b (j+1))
        (AtDispatchEntry w e sig b j i ip) := by
  rcases h.call.dispatch with ⟨_,ready⟩ | ⟨_,pending,db⟩
  · exact ⟨0,.inl rfl,.here (h.direct ready)⟩
  · have p := fullPlan h.env pending db h.clean h.start.off h.call.conditions
    exact ⟨13,.inr rfl,p.weaken fun q => h.resumed q⟩

def DispatchStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k b c o => Physical w e sig k b c o ∨ KernelChecked w e sig k b c o

namespace DispatchStep
variable (h : DispatchStep w e sig k c d o)
include h

theorem run : RunEdge w e sig k c d o := h.elim Physical.run KernelChecked.run

theorem priv : c.cpu.CPL = 0 ∧ d.cpu.CPL = 0 := h.elim Physical.priv KernelChecked.priv

theorem root : d.cpu.CR3 = c.cpu.CR3 := h.elim (fun p => p.passage.root) KernelChecked.root

theorem modelReplay : BootPair.ModelReplay w e sig k c := by
  rcases h with q | q <;> exact q.modelReplay

theorem replays : MacLog.Replays e (raiseSignal (sig k) c) :=
  h.elim (fun p => p.passage.replays) KernelChecked.replays
end DispatchStep

end Kernel.Proofs.Direct.SlotModel.SysTransition
