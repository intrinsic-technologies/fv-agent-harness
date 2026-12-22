import Kernel.Proofs.AssemblySliceCost
import Kernel.Proofs.NicAdminMacKernel

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

def QuietStep (e : PlatformEnv) (sig : SignalSchedule) : Check := fun k x _ o =>
  RunMac.BeforeStore e (raiseSignal (sig k) x) ∧ o.mmioWrites = []

def QuietTick (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x y o =>
  CheckedTick w e sig b k x y o ∧ QuietStep e sig k x y o

def QuietCosted (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (V : Resume.Post) (k : Nat) (x : PlatformState) : Prop :=
  ∃ n, 0 < n ∧ Resume.PlanCost e sig (QuietTick w e sig b) n k x V

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l n : Nat} {o : StepObs} {P : Check} {V Z : Resume.Post}

namespace QuietTick

theorem tick (h : QuietTick w e sig b k x y o) : Tick w e sig b k x y o := h.1.1

theorem ofKernel (tick : CheckedTick w e sig b k x y o)
    (step : SlotModel.KernelChecked w e sig k x y o)
    (safe : NicExec.SafeJournal (storesAt e (raiseSignal (sig k) x))) :
    QuietTick w e sig b k x y o :=
  ⟨tick,NicAdmin.Mac.ordinary step safe⟩

end QuietTick

theorem QuietCosted.visit (h : QuietCosted w e sig b V k x) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (QuietTick w e sig b) n k x
      (fun j y => k < j ∧ V j y) := by
  obtain ⟨n,pos,plan⟩ := h
  refine ⟨n,pos,plan.history.weaken ?_⟩
  rintro j y ⟨_,lo,out⟩
  exact ⟨by omega,out⟩

end Kernel.Proofs.Direct.Assembly.Slice
