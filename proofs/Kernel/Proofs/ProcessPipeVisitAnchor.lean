import Kernel.Proofs.AssemblyPark
import Kernel.Proofs.SysTransitionDelivery

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (IssuedCall)
open SlotModel.Schedule (stateWord roundSlot)
set_option autoImplicit false

def Anchor (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (t : Nat) : Prop :=
  (∃ w j i n ip, IssuedCall w e sig b j i n ip ∧
    (regRax (traceWith e sig b j).cpu).toNat < 4 ∧ j < t ∧
    ∀ r, j < r → r ≤ t → (traceWith e sig b r).cpu.CPL ≠ 3) ∨
  (∃ w u ret idle first n flag k x l a,
    RunGuardCold.ParkHandler w e sig b u ret idle first n flag k x l a ∧
    (∀ d < n, stateWord x.cpu.external (roundSlot first d) ≠ 1) ∧
    l ≤ t ∧ ∀ r, l ≤ r → r ≤ t → (traceWith e sig b r).cpu.CPL ≠ 3)

end Kernel.Proofs.Direct.ProcessPipeVisit
