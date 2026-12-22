import Kernel.Proofs.UserFaultCheckedRound
import Kernel.Proofs.AssemblySliceFaultRoot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (ControlStep RestoreRoot slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b base : PlatformState} {k first n : Nat} {ret : Addr} {idle : Bool} {u : Option (Fin 16)}

def ScanDecision (idle : Bool) (first n : Nat) (ret : Addr) (tail : Nat) (c : PlatformState) : Prop :=
  (tail = 0 ∧ ∃ d, n ≤ d ∧ d < 16 ∧
    (∀ j, n ≤ j → j < d → skipWord c.cpu.external (roundSlot first j)) ∧
    stateWord c.cpu.external (roundSlot first d) = 2 ∧
    RetryAt first d (scanBP idle) (view c) ∧ c.cpu.GPR[4] = scanTop idle ∧
    ScanWords idle first ret c.cpu.external) ∨
  (tail = 10 ∧ (∀ j, n ≤ j → j < 16 → skipWord c.cpu.external (roundSlot first j)) ∧
    ScanReturn idle ret 0xffffffff (view c)) ∨
  (tail = 9 ∧ ∃ d v, RunAt first n d v c.cpu.external ∧ ScanReturn idle ret (slotNum v) (view c))

structure ScanExit (w : InitialWorld) (e : PlatformEnv) (idle : Bool) (first n : Nat)
    (ret : Addr) (u : Option (Fin 16)) (b : PlatformState) (tail : Nat) (c : PlatformState) : Prop where
  ctx : Context w e c
  kept : Kept b c
  data : DataKept b c
  cache : Trap.Caches b c
  frame : Frame Inputs b.cpu.external c.cpu.external
  root : RestoreRoot c.cpu.external u
  decision : ScanDecision idle first n ret tail c

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
