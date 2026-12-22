import Kernel.Proofs.PrepMsrKillStack
import Kernel.Proofs.UserFaultCleanupValues
import Kernel.Proofs.PlanHistory

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.PageTable
open Kernel.Proofs.Direct.ProcessRun (entryAddr lm)
open Kernel.Proofs.Direct.UserMap (count_nat leaves)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch
open Kernel.Proofs.Direct.SlotModel.ProcessRun (ExitSaved)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l : Nat} {p i : Fin 16} {x y : View} {r : Regs} {b c : PlatformState}

theorem cleanupFamily (h : Cleaned w e p i base b c) (f : Family b.cpu.external) :
    Family c.cpu.external := by
  apply f.frame (h.roles stack)
  apply h.effect.frame.mono
  intro q hq
  have := count_nat i
  have := (SlotInit.bounds i 3 (by decide)).1
  unfold Window at hq
  refine ⟨Workspace.input (.inl ⟨by omega,by omega⟩),?_⟩
  rw [stack.bottom]
  unfold base leaves Window
  simp only [BitVec.reduceToNat]
  omega

def inactiveCost (m : Ram) (i : Fin 16) := 131098 + (ownerCost m i + 2)

structure AtOrphans (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (b : PlatformState) (p i : Fin 16) (l : Nat) (c : PlatformState) : Prop where
  path : Span e sig (CleanupStep w e sig) k b l c
  length : k + inactiveCost b.cpu.external i ≤ l
  clean : Cleaned w e p i base b c
  selected : Trap.Selected w e p c
  slot : memLoad c.cpu.external 0x20d1f0 32 = memLoad b.cpu.external 0x20d1f0 32
  victim : Victim p i c.cpu.external
  values : ∀ v u, userMappedByte c.cpu.external v u p ↔ userMappedByte b.cpu.external v u p
  cleared : ∀ v u, ¬ userMappedByte c.cpu.external v u i

end Kernel.Proofs.Direct.SlotModel.Kill
