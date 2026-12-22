import Kernel.Proofs.BootContinuationPerturb
import Kernel.Proofs.UserRunBoot
import Kernel.Proofs.UserRunOutcome

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {i : Fin 16}

theorem BootOutcome.modelReplay (h : BootOutcome w i e (raiseSignal (sig k) b)) :
    BootPair.ModelReplay w e sig k b := by
  intro s source start model J x ctx
  rcases h with ⟨gap,again⟩ | ⟨v,_,_,again⟩
  · exact BootPair.ModelReplay.userGap gap again ctx
  · exact BootPair.ModelReplay.reexec (t := v) again ctx

theorem Synchronous.modelReplay (h : Synchronous i e (raiseSignal (sig k) b)) (hw : valid w) :
    BootPair.ModelReplay w e sig k b :=
  (h.boot hw).modelReplay

theorem Synchronous.paired (h : Synchronous i e (raiseSignal (sig k) b))
    (hw : valid w) (masked : b.cpu.RFLAGS.extractLsb' 9 1 = 0#1) :
    Attempt w e sig k b i ∧ BootPair.ModelReplay w e sig k b :=
  ⟨of_sweep hw masked h.outcome,h.modelReplay hw⟩

end Kernel.Proofs.Direct.UserRun
