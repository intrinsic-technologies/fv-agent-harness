import Kernel.Proofs.NanoTimeKernel
import Kernel.Proofs.SlotModelHandlers
import Kernel.Proofs.NanoTimeBuffers
import Kernel.Proofs.UserCopyRunSlotSuccess

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b d : PlatformState} {u : Fin 16} {ip : Addr}
variable {i j k l a : Nat} {x y : View}

abbrev userLog (e : PlatformEnv) (sig : SignalSchedule) (model : PlatformState)
    (i j k : Nat) (u : Fin 16) (x : View) :=
  Authorized x.ram u e sig model i k (regRdi (traceWith e sig model j).cpu)
    (regRsi (traceWith e sig model j).cpu)

abbrev ClockStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (i j k : Nat) (u : Fin 16) (x : View) :=
  Secure (userLog e sig model i j k u x) w e sig

def Returned (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model : PlatformState) (i j k : Nat) (u : Fin 16) (ip : Addr) (b : PlatformState) :
    Resume.Post :=
  fun l c => HighCert.Ready w e c ∧ KernelState c ∧ Kept b c ∧ DataKept b c ∧
    UserState.Image c.cpu.external ∧ Response (userLog e sig model i j k u (view b))
      w e sig model i j k l u ip (view b) (view c)

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
