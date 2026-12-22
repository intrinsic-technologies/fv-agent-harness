import Kernel.Proofs.RegistryFileTables
import Kernel.Proofs.RegistryLoading
import Kernel.Proofs.RoleLoaderEndpoints
import Kernel.Proofs.ProcessRunBoot

namespace Kernel.Proofs.Registry
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees Direct
set_option autoImplicit false

structure BootRoles (m : Ram) : Prop where
  fields : ∀ i : Fin 16, i.val < 3 → RoleLoader.Fields m i
  free : FreeSlots m

variable {m n : Ram} {s : TraceStates} {k : Nat} {b : PlatformState}

theorem EmptyFiles.descriptors (h : EmptyFiles m) : RoleLoader.Descriptors m 0 :=
  RoleLoader.Descriptors.empty (fun i d => (h.fd_value i d).ram rfl)

theorem Loading.before_pipes (h : Loading 3 m) :
    BootRoles m ∧ RoleLoader.Descriptors m 0 ∧ FsRun.BootPipes 0 m :=
  ⟨⟨h.fields,h.free⟩,h.files.descriptors,h.files.boot_pipes⟩

theorem BootRoles.frame (h : BootRoles m) (f : Frame roleBytes m n) : BootRoles n :=
  ⟨fun i hi => (h.fields i hi).frame (f.mono fun _ hp => identity_roles hp),
    h.free.of_roles f⟩

theorem roles_of_ends (m : Ram) (r : Fin 4) : Frame roleBytes m (RoleLoader.installEnds m r) := by
  refine (RoleLoader.installEnds_frame m r).mono ?_
  rintro p hp ⟨i,d,inside⟩
  have out := role_outside_fd i hp
  unfold Window at inside
  rw [RoleLoader.fd_nat] at inside
  omega

theorem BootRoles.install (h : BootRoles m) (r : Fin 4) :
    BootRoles (RoleLoader.installEnds m r) :=
  h.frame (roles_of_ends m r)

theorem BootRoles.table (h : BootRoles b.cpu.external) : ProcessRun.BootTable b :=
  ProcessRun.BootTable.of_fields h.fields h.free.state

theorem BootRoles.start (h : BootRoles (s k).cpu.external) (first : Kernel.Proofs.Checked.FirstUser s k)
    (earlier : ∀ j < k, ProcessRun.NoServiceExec (s j)) : ProcessRun.Roles s k :=
  ProcessRun.Roles.start first h.table earlier

end Kernel.Proofs.Registry
