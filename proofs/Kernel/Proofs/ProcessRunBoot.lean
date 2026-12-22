import Kernel.Proofs.ProcessRunRoles
import Kernel.Proofs.RoleLoaderFields

namespace Kernel.Proofs.Direct.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem BootTable.of_fields {b : PlatformState}
    (init : ∀ i : Fin 16, i.val < 3 → RoleLoader.Fields b.cpu.external i)
    (free : ∀ i : Fin 16, 3 ≤ i.val → RoleLoader.field b.cpu.external i 688 = 0) :
    BootTable b := by
  refine ⟨?_,free⟩
  intro i hi
  have f := init i hi
  exact ⟨f.state,f.ppid,f.pid,f.uid,f.net,f.fs,f.fork⟩

theorem Roles.from_loader {s : TraceStates} {k : Nat} (first : Kernel.Proofs.Checked.FirstUser s k)
    (init : ∀ i : Fin 16, i.val < 3 → RoleLoader.Fields (s k).cpu.external i)
    (free : ∀ i : Fin 16, 3 ≤ i.val → RoleLoader.field (s k).cpu.external i 688 = 0)
    (earlier : ∀ j < k, NoServiceExec (s j)) : Roles s k :=
  Roles.start first (BootTable.of_fields init free) earlier

end Kernel.Proofs.Direct.ProcessRun
