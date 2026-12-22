import Kernel.Proofs.ChildRowBody
import Kernel.Proofs.NicAdminMacPhysKeep

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ChildKeep
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel
set_option autoImplicit false

def AllRows (a : Addr) : Prop := ∃ p : Fin 16, ChildRow.Body p a

def ParkKeep (a : Addr) : Prop := SysTransition.ParkKeep a ∨ AllRows a
def PhysKeep (a : Addr) : Prop := SysTransition.PhysKeep a ∨ AllRows a

def ExceptRow (K : Addr → Prop) (r : Nat) (a : Addr) : Prop :=
  K a ∧ ¬ ∃ q : Fin 16, q.val = r ∧ ChildRow.Body q a

def ParkKeepExcept (r : Nat) := ExceptRow ParkKeep r

structure Preservation (K : Addr → Prop) : Prop where
  frame : ∀ {m n : Ram}, Frame K m n → ∀ p, Frame (ChildRow.Body p) m n
  other : ∀ {m n : Ram} {r : Nat}, Frame (ExceptRow K r) m n →
    ∀ {p : Fin 16}, p.val ≠ r → Frame (ChildRow.Body p) m n
  used : ∀ {r : Nat} {a : Addr} (q : Fin 16),
    Window (0x212960 + 4120 * q.val) 4 a → (ExceptRow K r a ↔ q.val < 4)
  stack : ∀ {a : Addr}, K a → ¬ StackCopy.KStack a
  trap : ∀ {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {t : Nat} {a c : PlatformState} {o : StepObs} {D : Addr → Prop} {J : Addr → UInt8 → Prop},
    HighCert.TrapSecure D J w e sig t a c o → valid w →
    SysTransition.StoresAvoid K e sig t a → Frame K a.cpu.external c.cpu.external

end Kernel.Proofs.Direct.ChildKeep
