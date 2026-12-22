import Kernel.Proofs.IngressRunScrubEntry
import Kernel.Proofs.IngressRunScrub
import Kernel.Proofs.KeyWipePairRet

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions KeyHandoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 310000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {a b x y c : PlatformState} {s i j n : Nat} {I : Invariant} {up : Bool} {o : StepObs}

theorem Context.wipeTick (ctx : Context I FilterControl w e rx sig b i x y)
    (pre : PrivateBacked x.cpu.external) (edge : Edge e sig i x c o)
    (hit : WipeCheck w e sig i x c o) :
    x.cpu.CPL = 0 ∧ PrivateBacked c.cpu.external ∧ AtTick w e rx sig b i x y := by
  rcases hit with scrub | ret
  · obtain ⟨ring,log⟩ := scrubJournal scrub
    refine ⟨ring,fun p hp => SlotModel.HighCert.replayPresent edge log p (pre p hp),?_,
      fun _ _ left right => ctx.scrubEffects pre scrub left right⟩
    intro user
    rw [ring] at user
    contradiction
  · have quiet : NicExec.Quiet w e sig i x c o := .issue ip208c85 ret
    refine ⟨quiet.ring,quietBacked quiet pre edge,?_,
      fun _ _ left right => ctx.quietEffects pre quiet left right⟩
    intro user
    rw [quiet.ring] at user
    contradiction

end Kernel.Proofs.Direct.RunIngress
