import Kernel.Proofs.UserRunPrior
import Kernel.Proofs.SlotModelReturnPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.UserRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {j k : Nat}
variable {a b c : PlatformState} {i : Fin 16} {o : StepObs} {f : Addr}

theorem Trap.Interruption.prior (h : Trap.Interruption w e sig k b c o) : Prior sig (k+1) c := by
  cases h with
  | enter p =>
    apply Prior.clear
    unfold Resume.Pending
    rw [p.enter.cpu]
    intro bad
    change Asynchronous_Event_Type.No_Event = .NMI_Event at bad
    contradiction
  | leave p =>
    intro pending
    obtain ⟨n,_,lt,hit⟩ := p.consumes.2 pending
    exact ⟨n,lt,hit⟩

theorem Trap.Checked.prior (h : Trap.Checked w e sig k b c o) : Prior sig (k+1) c :=
  h.elim Trap.Interruption.prior fun ⟨_,ret⟩ => .trap ret

theorem Trap.Checked.priorBlock (path : Span e sig (Trap.Checked w e sig) j a k c)
    (h : Prior sig j a) : Prior sig k c :=
  path.fold (Prior sig) h fun _ _ _ _ _ _ step => step.prior

theorem ReturnStep.prior (h : ReturnStep w e sig i f k b c o) (start : Prior sig k b) :
    Prior sig (k+1) c := by
  cases h with
  | pause p => exact Prior.kernel (.inl p)
  | sysret => exact start.next fun p => p

end Kernel.Proofs.Direct.SlotModel
