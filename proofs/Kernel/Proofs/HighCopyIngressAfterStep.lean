import Kernel.Proofs.UserCopyRunPairTrace
import Kernel.Proofs.HighCopyIngressBacking
import Kernel.Proofs.NicExecIngressLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def CopyRead (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (D : Addr → Prop) : Prop :=
  ∀ p, HighCert.Dma p → D p → Excluded p → Kernel.Proofs.Checked.LiveAcceptedRxByte (accept w) e sig b k p

def PairedStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) : Check := fun k x c o =>
  SlotModel.KernelChecked w e sig k x c o ∨
  SlotModel.Trap.Checked w e sig k x c o ∨
  SlotModel.TrapLanding.UserStep w e sig k x c o ∨
  SlotModel.TrapLanding.Debug.Step w e sig k x c o ∨
  ∃ D L, SlotModel.HighCert.KernelTrace D L w e sig k x c o ∧ CopyRead w e sig b k D

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {b x y c : PlatformState} {k : Nat} {o : StepObs} {t u : BusCpu} {I : Invariant}
  {J : Strengthening}

theorem PairedStep.effects (h : PairedStep w e sig b k x c o)
    (ctx : Context I (Stage (Outside J)) w e rx sig b k x y)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false)
    (pre : PrivateBacked x.cpu.external)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u) :
    Effects (Stage (Outside J)) w e rx sig b k x y t u := by
  rcases h with kc | tr | us | db | ⟨_,_,trace,sel⟩
  · exact RunNmi.kernelEffects kc ctx normal pre left right
  · exact RunNmi.trapEffects tr ctx normal pre left right
  · exact us.effects ctx normal pre left right
  · exact db.effects ctx normal pre left right
  · exact ctx.copyKernelEffects normal trace (Copy.Agree.live ctx.pair sel) left right

theorem Remainder.firstUser (h : Remainder w e sig b k) :
    ∃ d, d ≤ k ∧ Kernel.Proofs.Checked.FirstUser (traceWith e sig b) d := by
  apply firstUserUpTo
  rcases h with ⟨d,lo,first,_⟩ | ⟨l,le,_,_,later,_⟩
  · exact ⟨d,lo,first.1⟩
  · exact ⟨l,le,later.user.cpu.ready.slot.user.cpl⟩

theorem Context.coveredNext (ctx : Context I J w e rx sig b k x y)
    (left : BusStep e (raiseSignal (sig k) x) t) : CoveredPrefix e sig b (k+1) := by
  refine covered_succ_iff.mpr ⟨ctx.left.covered,?_⟩
  have step : BusStep e (raiseSignal (sig k) (traceWith e sig b k)) t := by
    rw [ctx.left.actual]
    exact left
  exact RunSecurity.noGap step

end Kernel.Proofs.Direct.RunIngress
