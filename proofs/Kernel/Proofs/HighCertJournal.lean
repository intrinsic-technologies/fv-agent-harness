import Kernel.Proofs.HighCertWitness
import Kernel.Proofs.MacLogJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.HighCert
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192

theorem Trace.replays {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
    {b c : PlatformState} {o : StepObs} (h : Trace D J w e sig i b c o) :
    MacLog.Replays e (raiseSignal (sig i) b) := by
  cases h with
  | issue step =>
    obtain ⟨_,issued,_⟩ := step.bus
    exact MacLog.Replays.realizes issued.uniform.1 issued.raw
  | enter _ trip =>
    exact MacLog.Replays.pushes trip.uniformEnter.1 _ (Nmi.enter_bus _ _)
  | leave _ trip =>
    exact MacLog.Replays.unchanged trip.uniformLeave.1 rfl

end Kernel.Proofs.Direct.HighCert
