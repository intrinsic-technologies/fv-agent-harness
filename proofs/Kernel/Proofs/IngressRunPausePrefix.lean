import Kernel.Proofs.IngressRunMaskPlan
import Kernel.Proofs.RunNmiPaired

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

structure PairedUntil (I : Invariant) (w : InitialWorld) (e : PlatformEnv) (rx : Rx)
    (sig : SignalSchedule) (b : PlatformState) (start k : Nat) : Prop where
  ctx : Context I FilterControl w e rx sig b k (traceWith e sig b k)
    (traceWith (withRx e rx) sig b k)
  same : CpuEq (traceWith e sig b k) (traceWith (withRx e rx) sig b k)
  backed : PrivateBacked (traceWith e sig b k).cpu.external
  outputs : ∀ a, start ≤ a → a < k →
    SameOutputs (obsWith e sig b a) (obsWith (withRx e rx) sig b a)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b z d : PlatformState} {start k j h : Nat} {I : Invariant} {i : Fin 16}
  {o r : StepObs}

theorem PairedUntil.tick (old : PairedUntil I w e rx sig b start k)
    (first : RunNmi.PairedTick I (Outside InFilter) w e rx sig b k d) :
    PairedUntil I w e rx sig b start (k+1) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [first.ctx.left.actual]
    exact first.ctx
  · rw [first.ctx.left.actual]
    exact first.same.cpu
  · rw [first.ctx.left.actual]
    exact first.backed
  · intro a lo hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq | lt
    · rw [eq]
      exact first.outputs
    exact old.outputs a lo lt

end Kernel.Proofs.Direct.RunIngress
