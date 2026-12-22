import Kernel.Proofs.ProcessSwitchInterrupt
import Kernel.Proofs.ProcessNmi

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

structure Simd (x y : PlatformState) : Prop where
  xmm : ∀ g : Fin 16, (y.cpu.ZMM[g.val]'(by omega)).extractLsb' 0 128 =
    (x.cpu.ZMM[g.val]'(by omega)).extractLsb' 0 128
  mxcsr : y.cpu.MXCSR = x.cpu.MXCSR

def ScalarReturns : Prop :=
  ∀ {w e sig b j l}, Booted pin w e b → CoveredPrefix e sig b l →
    ProcessView.Next (traceWith e sig b) 2 j l → ProcessView.Call pin (traceWith e sig b) 2 j →
    ProcessView.nr (traceWith e sig b) j < 2 →
    ProcessView.Registers (traceWith e sig b) j l ∧ Simd (traceWith e sig b j) (traceWith e sig b l)

theorem noCall {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {j l : Nat}
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (next : ProcessView.Next (traceWith e sig b) i j l)
    (miss : ¬ ProcessView.Call pin (traceWith e sig b) i j) :
    ProcessView.Resume pin e sig b i j l := by
  rcases Nat.eq_or_lt_of_le (show j+1 ≤ l from next.order) with eq | delay
  · exact .inl eq.symm
  obtain ⟨_,_,_,trip⟩ := interrupted boot cov next delay miss
  exact trip.processResume (ProcessBoundary.replay boot) (cov.mono (Nat.le_of_lt next.order))
    rfl next

end Kernel.Proofs.Direct.ProcessSwitch
