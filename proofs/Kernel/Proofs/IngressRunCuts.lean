import Kernel.Proofs.IngressRunMaskActual

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b z : PlatformState} {k j p : Nat} {I P : Invariant} {J : Strengthening}
  {t u : BusCpu} {o : StepObs} {slot : Fin 16} {f : ByteArray} {pkt : RxCompletion}
  {cs ds : List RxCompletion} {L : Addr → UInt8 → Prop}

theorem Context.leftAt (ctx : Context I J w e rx sig b k x y) :
    RunSecurity.At I w e sig b k x :=
  ⟨ctx.left.initial,ctx.left.covered,ctx.left.actual,ctx.left.inv,ctx.left.intact,
    ctx.left.cfg,ctx.pair.indexL,ctx.pair.clockL⟩

theorem Context.splitFilter (ctx : Context I FilterControl w e rx sig b k x y)
    (left : BusStep e (raiseSignal (sig k) x) t)
    (right : BusStep (withRx e rx) (raiseSignal (sig k) y) u)
    (normal : Together x y ∨ CpuEq x y ∧ x.cpu.Event_Blocked.NMI_BLOCKED = false →
      Effects FilterControl w e rx sig b k x y t u) :
    Effects FilterControl w e rx sig b k x y t u := by
  rcases ctx.pair.extra.control with both | same | privateStep
  · exact normal (.inl both)
  · exact normal (.inr same)
  · exact privateStep.retire ctx left right

end Kernel.Proofs.Direct.RunIngress
