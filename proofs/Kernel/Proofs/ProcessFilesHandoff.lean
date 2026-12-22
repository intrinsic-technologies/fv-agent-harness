import Kernel.Proofs.ProcessFilesHandlers
import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.ProcessSwitchWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {num : Nat}

theorem HistoryFor.ofWords (tail : ProcessSwitch.AnswerReturns w e sig b)
    (fx : EffectFor w e sig b num) (reply : WordsFor w e sig b num) :
    HistoryFor w e sig b num := by
  refine ⟨fx,?_,?_⟩
  · dsimp only
    intro i j l hb cov call nr file lt user
    have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
    obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono lt) call
    rw [sim.state (cov.mono (Nat.le_of_lt lt))] at nr file
    rw [sim.state cov] at user
    obtain ⟨t,m,_,before,le,app,_⟩ := reply ent issued nr file lt user
    exact ⟨t,Nat.lt_of_lt_of_le before le,physicalApplied sim (cov.mono (by omega)) app⟩
  · dsimp only
    intro i j l hb cov call nr file next
    have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
    obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono next.order) call
    rw [sim.state (cov.mono (Nat.le_of_lt next.order))] at nr file
    have user := next.stop.1
    rw [sim.state cov] at user
    exact ProcessSwitch.fileWordsReturned tail issued cov next
      (reply ent issued nr file next.order user)

end Kernel.Proofs.Direct.ProcessFiles
