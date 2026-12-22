import Kernel.Proofs.LoaderBoundaryColdCallers
import Kernel.Proofs.LoaderBoundaryColdDescriptor

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
open X86.Machine Kernel.Spec Kernel.Spec.World RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction RoleLoader.Cold.enter_roles
boundary_direction RoleLoader.Cold.role_entry
boundary_direction RoleLoader.Cold.invoke_init
boundary_direction RoleLoader.Cold.invoke_image
boundary_direction RoleLoader.Cold.validate_call

variable {w : InitialWorld} {x t u : View} {r : Role}

theorem begin_role (r : Role) (pc : x.pc = r.start) (sp : x.regs[4] = 0x123ffd0)
    (img : Image w r x.ram) : LowGuard 31 x (InitCall w r x) := by
  refine (LowGuard.ofDirect (Checked.RoleLoader.Cold.role_entry r pc sp)).bind
    (k := 18) fun y h => ?_
  refine (checkDescriptor r (h.image img) h.pc h.slot h.desc).bind (k := 7) fun _ d => ?_
  exact LowGuard.ofDirect (Checked.RoleLoader.Cold.invoke_init h d)

theorem invoke_validating (init : Initialized w r t u) (call : InitCall w r x t)
    (img : Image w r x.ram) : LowGuard 20 u (Validating w r x) := by
  apply LowGuard.ofDirect
  refine (Checked.RoleLoader.Cold.invoke_image init call img).bind (m := 13) fun v post => ?_
  exact (Checked.RoleLoader.Cold.validate_call post.1).weaken fun _ c =>
    c.start post.1 post.2 init call

theorem LowGuard.present {n : Nat} {Q : View → Prop} (h : LowGuard n x Q)
    (pres : Direct.Present x.ram) : LowGuard n x (fun y => Q y ∧ Direct.Present y.ram) := by
  induction h with
  | done p => exact .done ⟨p,pres⟩
  | @issue _ u _ _ op site ip g safe _ ih =>
    exact .issue site ip g safe fun s => ih s fun a ha =>
      ProcRecovery.effectBacked u (op.eval u s) a (pres a ha)

end Kernel.Proofs.Direct.LoaderBoundary.Direction
