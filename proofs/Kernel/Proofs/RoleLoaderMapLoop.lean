import Kernel.Proofs.RoleLoaderMapCalls
import Kernel.Proofs.RoleLoaderMapState
import Kernel.Proofs.UserMapRunPagePublic
import Kernel.Proofs.UserMapRunPageLive

namespace Kernel.Proofs.Direct.RoleLoader
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open UserMap HighCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def StackLog (i : Fin 16) (J : Addr → UInt8 → Prop) :=
  ∀ k, k < 256 → ∀ j, j < 4096 → J (frameBase i (stackPage k) + bump j) 0

def StackLoop (i : Fin 16) (s info : Addr) (m : Ram) (k : Nat) (y : View) :=
  MapLoop i s k y ∧ MapState i s info m k y.ram

structure StackMapped (i : Fin 16) (s info : Addr) (x y : View) : Prop where
  pc : y.pc = 0x201768
  regs : StackRegs i s y
  state : MapState i s info x.ram 256 y.ram

variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {s info ret : Addr} {m : Ram} {k : Nat} {x y : View}

theorem StackLog.of_slot (log : ∀ a, (c6iMetalLayout.slotRange i).contains a → J a 0) :
    StackLog i J := by
  intro k hk j hj
  apply log
  have small := stack_small hk
  apply small.frame_byte i
  have := small.frame_hi i
  unfold Window bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem StackCall.map (c : StackCall i s k ret x) (hw : valid w)
    (a : MapState i s info m k x.ram) (low : 0x123fe40 ≤ s.toNat) (stack : CommitStack s)
    (target : ret.toNat < 2^30) (hk : k < 256) (log : StackLog i J) :
    PublicTrack w D J 2108 x (fun y => MapPost i (stackPage k) (s+8) ret x y ∧
      MapState i s info m (k+1) y.ram) := by
  have h := c.caller low stack target a.layout a.tree a.back hk
  have run := PublicTrack.map_page (D := D) (J := J) hw h (fun _ => log k hk)
  rw [a.pages.cost hk] at run
  exact run.weaken fun _ post => ⟨post,a.advance h stack hk post⟩

def stackCost := 2122 + (2117 * 255 + 3)

end Kernel.Proofs.Direct.RoleLoader
