import Kernel.Proofs.IngressRunInstaller
import Kernel.Proofs.IngressRunStartupTick
import Kernel.Proofs.ConsoleRunReportTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions EntryRestore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {a b x y c : PlatformState} {s i j : Nat} {I : Invariant} {up : Bool}

theorem Context.installerTick {k : Nat} {u d v : PlatformState} {o : StepObs}
    (now : Context I FilterControl w e rx sig b k u d) (back : PrivateBacked u.cpu.external)
    (edge : Edge e sig k u v o)
    (hit : Handoff.EntryCheck w e sig k u v o ∨ Console.Payload.InstallCheck w e sig k u v o) :
    u.cpu.CPL = 0 ∧ PrivateBacked v.cpu.external ∧ AtTick w e rx sig b k u d := by
  have ring : u.cpu.CPL = 0 := hit.elim Handoff.EntryCheck.ring Console.Payload.InstallCheck.ring
  have log := hit.elim Handoff.EntryCheck.replays installReplay
  refine ⟨ring,fun p hp => SlotModel.HighCert.replayPresent edge log p (back p hp),?_,?_⟩
  · intro user
    rw [ring] at user
    contradiction
  · intro t v' left right
    rcases hit with entry | install
    · exact now.handoffEffects back entry left right
    · exact now.installEffects back install left right

end Kernel.Proofs.Direct.RunIngress
