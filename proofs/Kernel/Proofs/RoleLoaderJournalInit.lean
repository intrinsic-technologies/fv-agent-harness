import Kernel.Proofs.RoleLoaderJournalPublish
import Kernel.Proofs.LoaderBoundaryColdDescriptor

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open Kernel.Spec Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

theorem proc_init_boot {w : InitialWorld} {r : Role} {a x : View}
    (call : InitCall w r a x) (layout : UserMap.LayoutWords x.ram)
    (code : Immutable x.ram) (loading : Registry.Loading r.slot.val x.ram) :
    LoaderBoundary.Direction.LowGuard 6279 x (Initialized w r x) := by
  refine (LoaderBoundary.Direction.LowGuard.ofDirect (run_to_pid call)).bind (k := 2601) ?_
  rintro u ⟨ip,y,cl,eq,mem⟩
  refine (LoaderBoundary.Direction.allocate ip).bind (k := 2598) fun v pid => ?_
  exact LoaderBoundary.Direction.LowGuard.ofDirect
    (run_after_pid call layout code loading cl eq mem pid)

end Kernel.Proofs.Direct.RoleLoader.Journal
