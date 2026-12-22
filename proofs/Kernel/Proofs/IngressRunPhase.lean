import Kernel.Proofs.IngressRunBefore

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {rx : Rx}
  {x y b : PlatformState} {k : Nat} {I : Invariant} {J : Strengthening}

theorem replaceSpan {j : Nat} (path : Span e sig (ColdRx e sig) j b k x) (rx : Rx) :
    Span (withRx e rx) sig (ColdRx (withRx e rx) sig) j b k x := by
  induction path with
  | zero => exact .zero _ _
  | snoc _ _ chk ih => exact .snoc ih (chk rx) chk

theorem BeforePosts.replace (h : BeforePosts e sig b k x) (rx : Rx) :
    BeforePosts (withRx e rx) sig b k x := ⟨replaceSpan h.path rx⟩

end Kernel.Proofs.Direct.RunIngress
