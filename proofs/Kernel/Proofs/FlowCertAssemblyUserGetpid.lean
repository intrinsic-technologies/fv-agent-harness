import Kernel.Proofs.FlowCertAssemblyUserRequest
import Kernel.Proofs.IngressRunRequest
import Kernel.Proofs.UserRunMapped
import Kernel.Proofs.UserRunPauses

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

theorem userByteAfterPauses (cpu : UserRun.AtUser w sig k i x)
    (path : RunNmi.UserPauses i w e sig k x l z) (va : Nat) (v : UInt8) :
    userMappedByte z.cpu.external va v i ↔ userMappedByte x.cpu.external va v i := by
  induction path with
  | nil => exact Iff.rfl
  | cons trip _ rest =>
    exact (rest (trip.atUser cpu)).trans (cpu.resumeMapped trip va v)

theorem User.fetchAtUser (src : User w e sig b k x i)
    (p : Here w e sig b k x) (single : x.cpu.Debug_Single_Step_Trap_Detected = false)
    (user : (traceWith e sig b (k+1)).cpu.CPL = 3) :
    UserRun.CanFetch e (raiseSignal (sig k) x) := by
  apply RunNmi.canFetch (src.cpu.ready.toSource.raise _)
  · intro take
    obtain ⟨y,z,a,r,irq⟩ := RunNmi.atUserTrip src.cpu (UserRun.at_prefix p) take
    have actual := (irq.trip.enter.actual p.atIndex p.covered).2.1
    rw [actual,irq.landing.1] at user
    contradiction
  · rcases sig k with _ | (_ | _) <;> exact single

end Kernel.Proofs.Direct.Assembly
