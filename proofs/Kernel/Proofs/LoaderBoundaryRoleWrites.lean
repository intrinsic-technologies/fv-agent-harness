import Kernel.Proofs.UserRunFrame
import Kernel.Proofs.HighCertPublic
import Kernel.Proofs.RoleLoaderImage

namespace Kernel.Proofs.Direct.LoaderBoundary
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b : PlatformState} {x : View} {i n m : Nat} {r : RoleLoader.Role}
  {reg : Regs} {Q R : View → Prop} {D : Addr → Prop} {J : Addr → UInt8 → Prop}

def RoleWrites (p : Addr) (_ : UInt8) : Prop :=
  ∃ role : RoleLoader.Role, (c6iMetalLayout.slotRange role.slot).contains p

theorem RoleWrites.safe (hw : valid w) : HighCert.Protects w RoleWrites := by
  rintro _ _ ⟨role,hp⟩ fixed
  exact (UserRun.fixed_away (i := role.slot) hw fixed).1 hp

theorem RoleWrites.noDma (hw : valid w) : ∀ p v, RoleWrites p v → ¬ c6iMetalLayout.nicDma.contains p := by
  rintro _ _ ⟨role,hp⟩ dma
  exact (UserRun.nic_away (i := role.slot) hw (.inl dma)).1 hp

end Kernel.Proofs.Direct.LoaderBoundary
