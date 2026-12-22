import Kernel.Proofs.RegistryNicFrame
import Kernel.Proofs.NicExecJoin

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World (InitialWorld StatesAgreeOutside)
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {i k : Nat} {m n : Ram} {p : Addr} {P : Addr → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem image_fixed (hw : valid w) (hp : RoleLoader.Area p) : nicFixed w p := by
  have stable := NicExec.roleStable hw hp
  unfold RoleLoader.Area at hp
  have noNic : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
    unfold NicMemory
    rw [nic_addr hw]
    change ¬ DeviceSafe p
    unfold DeviceSafe
    omega
  exact ⟨stable,noNic,by unfold Window; omega,by unfold Window; omega⟩

def Images (w : InitialWorld) (m : Ram) : Prop :=
  ∀ r, RoleLoader.Image w r m

omit [Kernel.Proofs.NetworkConfig] in
theorem Images.frame (h : Images w m) (keep : Frame RoleLoader.Area m n) :
    Images w n :=
  fun r => (h r).frame (keep.mono (RoleLoader.region_area r))

end Kernel.Proofs.Registry
