import Kernel.Proofs.FlowCertTransportEarlyColdDescriptor
import Kernel.Proofs.LoaderBoundaryColdRoles
import Kernel.Proofs.NicBarEarlyRamfs

namespace Kernel.Proofs.Direct.NetRun.Early.Cold
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open LoaderBoundary
open LoaderBoundary.Direction (Marked)
open EntryRestore.Handoff (StringReady)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

open RoleLoader
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Cold.role_entry
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Cold.invoke_init
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Cold.invoke_image
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Cold.validate_call

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c model : PlatformState} {x : View} {i j k n m : Nat}
  {Q R : View → Prop} {S : Resume.Post}

variable {r : Role} {t u : View}

theorem begin_role (r : Role) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0)
    (img : Image w r x.ram) : LowGuard 31 x (InitCall w r x) := by
  refine (LowGuard.ofDirect (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Cold.role_entry r pc sp)).bind
    (k := 18) fun y h => ?_
  refine (checkDescriptor r (h.image img) h.pc h.slot h.desc).bind (k := 7) fun _ d => ?_
  exact LowGuard.ofDirect (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Cold.invoke_init h d)

theorem invoke_validating (init : Initialized w r t u) (call : InitCall w r x t)
    (img : Image w r x.ram) : LowGuard 20 u (Validating w r x) := by
  apply LowGuard.ofDirect
  refine (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Cold.invoke_image init call img).bind (m := 13) fun v post => ?_
  exact (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.RoleLoader.Cold.validate_call post.1).weaken fun _ c =>
    c.start post.1 post.2 init call

end Kernel.Proofs.Direct.NetRun.Early.Cold
