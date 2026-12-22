import Kernel.Proofs.NanoTimeDispatchReturn
import Kernel.Proofs.NanoTimeFault

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {u : Fin 16} {s ret tick code : Addr} {x y z : View}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i n : Nat}
variable {b : PlatformState} {J : Addr → UInt8 → Prop}

structure ErrorReturn (s ret code : Addr) (x y : View) : Prop where
  exit : Exit ret code x y
  frame : Frame (intact s) x.ram y.ram
  slots : ∀ v, Frame (c6iMetalLayout.slotRange v).contains x.ram y.ram

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
