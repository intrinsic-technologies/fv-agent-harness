import Kernel.Proofs.RunIngress
import Kernel.Proofs.RunServiceRam

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b : PlatformState} {i j p : Nat} {I : Invariant} {J : Strengthening}
  {f g : ByteArray} {c d : RxCompletion} {cs ds : List RxCompletion} {whole : Bool}

theorem payloadSame {m : Ram} {id off : Nat}
    (left : RunService.Payload m id off f) (right : RunService.Payload m id off g)
    (size : f.size = g.size) : f = g := by
  apply ByteArray.ext_getElem size
  intro k kf kg
  have eq := Option.some.inj ((left k kf).symm.trans (right k kg))
  rw [getElem!_pos f k kf,getElem!_pos g k kg] at eq
  exact eq

end Kernel.Proofs.Direct.RunIngress
