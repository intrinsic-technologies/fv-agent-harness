import Kernel.Proofs.RegistryImages
import Kernel.Proofs.RegistryPaths
import Kernel.Proofs.RoleLoaderBacking

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Statement
open Direct
open scoped X86.Machine.Hardware
set_option autoImplicit false

structure LoaderInputs (w : InitialWorld) (m : Ram) : Prop where
  images : Images w m
  loading : Loading 0 m
  layout : UserMap.LayoutWords m
  counters : RoleLoader.Counters m 1

def loaderBytes (p : Addr) := RoleLoader.Area p ∨ loadingBytes p ∨ layoutControls p

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {k : Nat} {m n : Ram} {p : Addr} {r : Regs}

omit [Kernel.Proofs.NetworkConfig] in
theorem loader_fixed (hw : valid w) (hp : loaderBytes p) : nicFixed w p := by
  rcases hp with area | load | layout
  · exact image_fixed hw area
  · have := loading_bounds load
    exact nic_fixed_below hw (by omega)
  · have := layout_control_bounds layout
    exact nic_fixed_below hw (by omega)

omit [Kernel.Proofs.NetworkConfig] in
theorem LoaderInputs.frame (h : LoaderInputs w m) (f : Frame loaderBytes m n) : LoaderInputs w n :=
  ⟨h.images.frame (f.mono fun _ => Or.inl),h.loading.frame (f.mono fun _ hp => .inr (.inl hp)),
   h.layout.frame (f.mono fun _ hp => .inr (.inr (.inl hp))),
   h.counters.frame (f.mono fun _ hp => .inr (.inr (.inr hp)))⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem LoaderInputs.source (h : LoaderInputs w m) (role : RoleLoader.Role) :
    HighCert.Read m role.source role.source (role.bytes w).size :=
  (h.images role).sourceRead

end Kernel.Proofs.Registry
