import Kernel.Proofs.AssemblySliceVisit
import Kernel.Proofs.SysTransitionPidRegistered

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.PageTable Kernel.Spec.Elf Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (procTF_nat)
open Kernel.Proofs.Direct.SysTransition (fetchedFlags)
open Kernel.Proofs.Direct.SlotModel.Schedule (HeldBytes Parked)
open Kernel.Proofs.Direct.Assembly.Slice (Program Landing Request callerPC)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {b a x y z c : PlatformState} {m i j k l t u : Nat} {entry sp ret : Addr}

theorem peerPreserved {p q : Fin 16} (ne : p ≠ q)
    (user : UserRun.AtUser w sig l q y)
    (path : Span e sig (UserRun.UserEdge w e sig b q) l y t z) :
    Schedule.Preserved p y.cpu.external z.cpu.external := by
  have stable := (UserRun.UserEdge.protect path user).2.1
  refine ⟨stable.mono ?_,stable.mono fun _ h => .inr (.inr (.inr (.inr ⟨p,ne,h⟩)))⟩
  rintro addr (pt | field)
  · exact .inr (.inr (.inl pt))
  · left
    change 0x200000 ≤ addr.toNat ∧ addr.toNat < 0x1200000
    unfold Window at field
    rw [procTF_nat] at field
    omega

end Kernel.Proofs.Direct.SlotModel.SysTransition
