import Kernel.Proofs.LoaderBoundary
import Kernel.Proofs.Readback
import Kernel.Proofs.RoleLoaderStatic

namespace Kernel.Proofs.Direct
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace LoaderBoundary

structure ControlWrite (a : Addr) (v : BitVec 32) (m t : Ram) : Prop where
  inside : Inside RoleLoader.Controls a 4
  result : Frame Direct.Inputs (memStore m a v) t

variable {a : Addr} {v pid : BitVec 32} {m t : Ram} {x y z : View} {pc : Addr}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState}

theorem controls_input {p : Addr} (hp : RoleLoader.Controls p) : Direct.Inputs p :=
  Workspace.input (.inr (.inl hp))

theorem ControlWrite.read (h : ControlWrite a v m t) : memLoad t a 32 = v :=
  (h.result.load (n := 32) (h.inside.mono fun _ => controls_input)).trans
    (read_back _ _ _ (by decide) (by decide))

end LoaderBoundary

end Kernel.Proofs.Direct
