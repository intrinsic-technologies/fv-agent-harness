import Kernel.Proofs.LoaderBoundaryLaunch
import Kernel.Proofs.RoleLoaderStart
import Kernel.Proofs.RoleLoaderCommit
import Kernel.Proofs.RegistryUser
import Kernel.Proofs.FsRunHandoff

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {a b : PlatformState}
  {x y z : View} {r : RoleLoader.Role} {m n : Ram} {k : Nat}

omit [Kernel.Proofs.NetworkConfig] in
theorem Matches.backed (mt : Matches x y) (pres : Present y.ram) : Present x.ram :=
  pres.frame fun p hp => (mt.mem p hp).symm

omit [Kernel.Proofs.NetworkConfig] in
theorem Launch.memory (pre : Launch w a x y) (mem : Registry.BootMemory x.ram) :
    Registry.BootMemory y.ram := by
  apply mem.frame
  apply pre.frame.mono
  intro p hp
  have := Registry.boot_bounds hp
  unfold Window
  omega

theorem Launch.code (pre : Launch w a x y) (code : Immutable x.ram) : Immutable y.ram := by
  apply code.frame
  apply pre.frame.mono
  intro p hp
  unfold imm inText inRO at hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Launch.fs (pre : Launch w a x y) (fs : FsRun.BootState w x.ram)
    (pres : Direct.Present y.ram) : FsRun.BootState w y.ram := by
  apply fs.tables _ (pre.inputs.loading.files.fd_tables pres)
  apply pre.frame.mono
  intro p hp
  unfold FsRun.Metadata Window at hp
  unfold Window
  omega

end Kernel.Proofs.Direct.LoaderBoundary
