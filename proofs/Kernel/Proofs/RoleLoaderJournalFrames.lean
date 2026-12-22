import Kernel.Proofs.RoleLoaderJournalDirection
import Kernel.Proofs.RoleLoaderJournalVector
import Kernel.Proofs.RoleLoaderJournalTf
import Kernel.Proofs.RoleLoaderJournalMode
import Kernel.Proofs.RoleLoaderJournalDirectory
import Kernel.Proofs.RoleLoaderJournalEnds
import Kernel.Proofs.RoleLoaderEnd

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction RoleLoader.Journal.string_call
boundary_direction RoleLoader.Journal.string_back
boundary_direction RoleLoader.Journal.vector_call
boundary_direction RoleLoader.Journal.clear_tf
boundary_direction RoleLoader.Journal.reset_stores
boundary_direction RoleLoader.Journal.reset_copy
boundary_direction RoleLoader.Journal.boot_mode
boundary_direction RoleLoader.Journal.break_stores
boundary_direction RoleLoader.Journal.zero_result
boundary_direction RoleLoader.Journal.release
boundary_direction RoleLoader.Journal.complete_role
boundary_direction RoleLoader.Journal.directory
boundary_direction RoleLoader.Journal.create_entry
boundary_direction RoleLoader.Journal.pipe_exit
boundary_direction RoleLoader.Journal.service_call
boundary_direction RoleLoader.Journal.private_argument

variable {n : Nat} {Q : View → Prop} {w : InitialWorld} {r : Role} {x y z t a : View}

theorem guard_present (run : LoaderBoundary.Direction.Guard n x Q) (pres : Present x.ram) :
    LoaderBoundary.Direction.Guard n x (fun y => Q y ∧ Present y.ram) := by
  induction run with
  | done h => exact .done ⟨h,pres⟩
  | @issue _ u _ _ op site ip g safe _ ih =>
    exact .issue site ip g safe fun sample => ih sample fun p hp =>
      ProcRecovery.effectBacked u (op.eval u sample) p (pres p hp)

end Kernel.Proofs.Direct.RoleLoader.Journal
