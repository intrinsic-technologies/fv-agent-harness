import Kernel.Proofs.Replay
import Kernel.Proofs.RunIngress

namespace Kernel.Proofs.Direct.RunIngress
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

variable {w : InitialWorld} {e : PlatformEnv} {rx : Rx} {sig : SignalSchedule}
  {b x y c : PlatformState} {i j k : Nat} {o : StepObs} {J : Strengthening} {t u : BusCpu}

def PublicIssue (e : PlatformEnv) (x : PlatformState) (t : BusCpu) : Prop :=
  ∀ {m : Ram} (status : UInt8), AgreeOutside Excluded m x.cpu.external →
    letI : Bindings := bindAt e x
    ∃ v, Uart.instruction {x.cpu with external := m} status = some (.next v) ∧
      Replay Excluded t v ⟨m,status,[],[]⟩

end Kernel.Proofs.Direct.RunIngress
