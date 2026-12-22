import Kernel.Proofs.RunNmiUserData
import Kernel.Proofs.UserRunReady
import Kernel.Proofs.UserRunLanding

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {b c d : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs} {i : Fin 16}

theorem Arrival.stable (h : Arrival w e sig k b d o) :
    Frame (Resume.StableByte w) b.cpu.external d.cpu.external := by
  have first := enter_frame e (raiseSignal (sig k) b)
  rw [(raised_fields (sig k) b).2.2.2.2.1] at first
  exact (first.mono fun _ hp => hp.1).trans (h.frame.mono fun _ hp => hp.2)

namespace UserRoundTrip
variable (p : UserRoundTrip i w e sig k b d c o r)
include p

theorem ready (old : UserRun.Ready i b) : UserRun.Ready i c :=
  ⟨p.post,p.ordinaryData old.data,p.ordinaryStack,p.flatStack,p.nonCode⟩

theorem conditions (old : UserRun.Conditions w sig k b) : UserRun.Conditions w sig (k+2) c :=
  ⟨p.support old.toSupport,⟨p.nonCode,p.flatStack,p.validMxcsr old.mxcsr⟩,p.prior,
    (UserRun.TableFrame.stable p.arrival.world p.trip.restore.frame).gdt old.gdt⟩

theorem resumeControl : RunControl c := by
  refine ⟨?_,p.post.masked⟩
  intro zero
  rw [p.post.slot.user.cpl] at zero
  contradiction

end UserRoundTrip

end Kernel.Proofs.Direct.RunNmi
