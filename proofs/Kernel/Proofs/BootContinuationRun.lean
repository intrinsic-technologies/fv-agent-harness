import Kernel.Proofs.BootContinuationPrefix
import Kernel.Proofs.RunCold

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {I : Invariant} {w : InitialWorld} {s : GrubBoot.State} {source tail : PlatformEnv}
  {start model b : PlatformState} {sig : SignalSchedule} {k : Nat}

theorem Resume.Boundary.restricted (h : Resume.Boundary I w tail sig model k b) :
    Direct.restricted w b.cpu.external :=
  (boot_restricted h.boot).frame (h.intact.frame.mono fun _ hp => .inr (.inr hp))

namespace BootPair

theorem rulesOfRun (rules : RunRules (RunCold.InPhase I))
    (replay : ∀ {sig k b}, Resume.Boundary (RunPrefix I) w tail sig model k b →
      ModelReplay w tail sig k b) (boot : Booted pin w tail model) :
    Rules w s source tail start model := by
  apply rulesOfReplay
  intro sig k covered _ _ _ _ _ _ ctx
  have h := Resume.Boundary.of_run rules.run boot covered
  rcases h.inv.2 with early | active
  · have path := RunCold.nextPath boot (RunCold.plan boot sig) RunCold.Finish.text early
    exact ModelReplay.cold (Nmi.atStep path (Nat.lt_succ_self k)).replay ctx
  · exact replay ⟨boot,covered,rfl,⟨h.inv.1,active⟩,h.intact,h.cfg⟩ ctx

end BootPair
end Kernel.Proofs.Direct
