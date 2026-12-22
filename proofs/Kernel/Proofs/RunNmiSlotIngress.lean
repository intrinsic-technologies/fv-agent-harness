import Kernel.Proofs.RunNmiIngress
import Kernel.Proofs.SlotModelKernel
import Kernel.Proofs.IngressRunSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunNmi
open X86 X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions RunIngress
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {b c d x y : PlatformState} {e : PlatformEnv} {w : InitialWorld}
variable {sig : SignalSchedule} {k : Nat} {o r : StepObs}
variable {I : Invariant} {J : Strengthening} {rx : Rx} {t u : BusCpu}

theorem slotLeave (p : SlotModel.KernelPause w e sig k x d c o r) :
    Replayable w e sig (k+1) d c r := by
  refine ⟨?_,?_,p.leave.frame,_,p.returning.uniform,?_⟩
  · rw [p.trip.delivery.rip]
    exact ⟨by decide,by decide⟩
  · have eq := SlotModel.stepCpu p.trip.enter (uniform_enter p.prepared).1
    exact (congrArg interruptFlag eq).trans (enter_masked e _)
  · intro pre
    change PrivateBacked (raiseSignal (sig (k+1)) d).cpu.external
    rw [(raised_fields (sig (k+1)) d).2.2.2.2.1]
    exact pre

theorem slotInterruptLocal (h : SlotModel.KernelInterruption w e sig k x c o)
    (ctx : Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (pre : PrivateBacked x.cpu.external) :
    (retiredMemory e (raiseSignal (sig k) x)).isSome =
      (retiredMemory (withRx e rx) (raiseSignal (sig k) y)).isSome ∧
      ∀ t u, BusStep e (raiseSignal (sig k) x) t →
        BusStep (withRx e rx) (raiseSignal (sig k) y) u →
        Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u := by
  cases h with
  | enter p =>
    exact Prepared.entryLocal p.prepared ctx (normal.elim And.left And.left) pre
  | leave p =>
    have same := normal.resolve_right fun bad => Bool.noConfusion (bad.2.symm.trans p.trip.block.2)
    exact returnLocal (slotLeave p) ctx same pre

theorem slotInterruptBacked (h : SlotModel.KernelInterruption w e sig k x c o)
    (pre : PrivateBacked x.cpu.external) : PrivateBacked c.cpu.external := by
  cases h with
  | enter p => exact Prepared.entryBacked p.prepared p.trip.enter pre
  | leave p => exact (slotLeave p).preserve pre p.trip.leave

theorem kernelEffects (h : SlotModel.KernelChecked w e sig k x c o)
    (ctx : Context I (Stage (RunIngress.Outside J)) w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (RunIngress.Outside J)) w e rx sig b k x y t u := by
  rcases h with pause | ⟨_,op⟩
  · exact (slotInterruptLocal pause ctx normal pre).2 _ _ left right
  · exact ctx.slotEffects (normal.elim And.left And.left) pre op left right

end Kernel.Proofs.Direct.RunNmi
