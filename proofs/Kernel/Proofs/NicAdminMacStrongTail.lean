import Kernel.Proofs.NicAdminMacStrongSteps
import Kernel.Proofs.RunGuardAnswerRoute

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Mac
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (ExitRecord)
open RunIngress (PairedAll PairedAny)
open Assembly.Slice (CheckedTick CheckedRest)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {o : StepObs} {i : Fin 16} {f : Addr}

theorem quietReturn (s : SlotModel.ReturnStep w e sig i f k x y o) :
    RunMac.BeforeStore e (raiseSignal (sig k) x) ∧ o.mmioWrites = [] := by
  refine ⟨?_,s.live.quiet.2.2⟩
  cases s with
  | pause p => exact pause p
  | sysret _ q =>
    exact noStores (.unchanged q.bus rfl) (Direct.SysTransition.sysret_live q).2.2.2.2.2.2.2.2.2

theorem quietExit (s : ExitRecord w e sig i f k x y o) :
    RunMac.BeforeStore e (raiseSignal (sig k) x) ∧ o.mmioWrites = [] :=
  s.1.1.elim (fun h => ordinary h s.1.2.safe) quietReturn

theorem checkedExit (s : ExitRecord w e sig i f k x y o) : CheckedRest w e sig b k x y o :=
  ⟨⟨s.tick b,KeyHandoff.exit_step s.1.1⟩,.inl (quietExit s)⟩

theorem pairedExit (s : ExitRecord w e sig i f k x y o) : PairedAll w e sig b k x y o :=
  Or.inl (PairedAny.exit s.1.1)

end Kernel.Proofs.Direct.NicAdmin.Mac
