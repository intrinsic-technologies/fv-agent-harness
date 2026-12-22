import Kernel.Proofs.HighCopyQuietTick

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

def AdoptedStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x _ _ =>
  MacLog.Replays e (raiseSignal (sig k) x) ∧
    MacLog.Protected (storesAt e (raiseSignal (sig k) x)) ∧
    MacLog.Untouched (storesAt e (raiseSignal (sig k) x)) ∧
    MacLog.Complete w (MacLog.stores e sig b) k

def DeviceStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x y o =>
  QuietStep e sig k x y o ∨ AdoptedStep w e sig b k x y o

def DeviceTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x y o =>
  CheckedTick w e sig b k x y o ∧ DeviceStep w e sig b k x y o

def DeviceCosted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (V : Resume.Post) (k : Nat) (x : PlatformState) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (DeviceTick w e sig b) n k x V

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l n : Nat} {o : StepObs} {P : Check} {V Z : Resume.Post}

namespace DeviceTick

theorem tick (h : DeviceTick w e sig b k x y o) : Tick w e sig b k x y o := h.1.1

theorem step (h : DeviceTick w e sig b k x y o) : DeviceStep w e sig b k x y o := h.2

end DeviceTick

theorem DeviceCosted.visit (h : DeviceCosted w e sig b V k x) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (DeviceTick w e sig b) n k x
      (fun j y => k < j ∧ V j y) := by
  obtain ⟨n,pos,plan⟩ := h
  refine ⟨n,pos,plan.history.weaken ?_⟩
  rintro j y ⟨_,lo,out⟩
  exact ⟨by omega,out⟩

end Kernel.Proofs.Direct.Assembly.Slice
