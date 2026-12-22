import Kernel.Proofs.UserMapRunLayout
import Kernel.Proofs.ResumeRoundTrip
import Kernel.Proofs.RoleLoaderStatic

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry

open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World (InitialWorld)
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Direct
set_option autoImplicit false

abbrev nicFixed (w : InitialWorld) (p : Addr) : Prop :=
  Resume.StableByte w p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧
  ¬ Window 0x1220000 0x20000 p ∧ ¬ Window 0x62a9c0 48 p

variable {m n : Ram} {p : Addr} {w : InitialWorld} {count k : Nat}
  {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem nic_fixed_below (hw : valid w) (low : p.toNat < 0x62a9c0) : nicFixed w p := by
  have noNic : ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p := by
    unfold NicMemory
    rw [nic_addr hw]
    change ¬ DeviceSafe p
    unfold DeviceSafe
    omega
  refine ⟨⟨?_,fun hit => noNic (nicAsyncDmaMemory_subset_nicMemory hw.1.nicMmioBaseValid hit)⟩,
    noNic,by unfold Window; omega,by unfold Window; omega⟩
  intro frame
  have lower : 0x1208fd8 ≤ p.toNat := frame.1
  omega

def layoutControls (p : Addr) := UserMap.layoutArea p ∨ RoleLoader.Controls p

omit [Kernel.Proofs.NetworkConfig] in
theorem layout_control_bounds (hp : layoutControls p) :
    0x20d020 ≤ p.toNat ∧ p.toNat < 0x20d1fc := by
  unfold layoutControls UserMap.layoutArea Window RoleLoader.Controls at hp
  omega

end Kernel.Proofs.Registry
