import Kernel.Proofs.LoaderBoundaryValidate
import Kernel.Proofs.RoleLoaderValidateLoad

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Elf Kernel.Proofs.KernelObjects.ElfLoader
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {a b c : PlatformState}
  {x y z : View} {r : RoleLoader.Role} {s : Addr} {n : Nat} {i : Fin 16}

theorem Matches.stackFrame (mt : Matches y z) (lo : 0x1220000 ≤ s.toNat)
    (hi : s.toNat + n ≤ 0x1240000) : Frame (Window s.toNat n) y.ram z.ram :=
  mt.mem.mono fun p hp => .inl (Workspace.input ((stack lo hi).2.2 p hp.1 hp.2))

end Kernel.Proofs.Direct.LoaderBoundary
