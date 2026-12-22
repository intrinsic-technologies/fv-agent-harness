import Kernel.Proofs.FsRunWorkDir
import Kernel.Proofs.FsRunHandoff
import Kernel.Proofs.RoleLoaderDirectory
import Kernel.Proofs.RegistryService

namespace Kernel.Proofs.Direct.FsRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.KernelObjects.Ramfs Kernel.Proofs.KernelObjects.FdPipe
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure RuntimeTables (w : InitialWorld) (m : Ram) : Prop where
  boot : BootState w m
  dir : WorkDir m
  files : FdTables m
  balanced : Balanced m
  ends : Ends m

variable {w : InitialWorld} {m n : Ram} {x y z : View}

theorem WorkDir.metadata (dir : WorkDir m) (fr : Frame Metadata m n) : WorkDir n := by
  apply dir.frame
  apply fr.mono
  intro a ha
  unfold Window at ha
  exact .inr ⟨by omega,by omega⟩

theorem WorkDir.directory (dir : WorkDir x.ram) (set : RoleLoader.Directory x y) :
    WorkDir y.ram := by
  apply dir.frame
  apply set.frame.mono
  intro a ha
  unfold Window at ha
  unfold RoleLoader.DirectoryKeep Window
  omega

theorem WorkDir.handoff (dir : WorkDir y.ram) (out : RoleLoader.Handoff y z) :
    WorkDir z.ram := by
  apply dir.frame
  apply out.frame.mono
  intro a ha
  unfold Window at ha
  apply RoleLoader.PipeKeep.high (by omega)
  unfold Window
  omega

theorem BootState.set_directory (h : BootState w x.ram) (set : RoleLoader.Directory x y) :
    BootState w y.ram := by
  rw [set.ram]
  exact h.directory _ _

theorem RuntimeTables.loader (boot : BootState w x.ram) (dir : WorkDir x.ram)
    (set : RoleLoader.Directory x y) (out : RoleLoader.Handoff y z) (present : Present z.ram) :
    RuntimeTables w z.ram := by
  obtain ⟨fd,bal⟩ := out.files.finish present
  exact ⟨(boot.set_directory set).handoff out,(dir.directory set).handoff out,fd,bal,out.files.ends⟩

end Kernel.Proofs.Direct.FsRun
