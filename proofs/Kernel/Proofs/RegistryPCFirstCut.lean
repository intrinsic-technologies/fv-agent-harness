import Kernel.Proofs.RegistryPCFirstLaunch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Registry
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Elf
open Kernel.Spec.Guarantees.Definitions Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 230000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {up : Bool}
  {model a c : PlatformState} {i j : Nat}

theorem FirstLaunch.result (h : FirstLaunch w e sig model up i a j c) :
    Returned w e sig model up (bump (elfEntry w.elfService)) 0x103feffc0
      (SysTransition.sanitize 2) j c := by
  obtain ⟨_,_,_,_,_,_,_,entry⟩ := h.via
  exact entry.result

theorem FirstLaunch.path (h : FirstLaunch w e sig model up i a j c)
    (prior : Span e sig (RunEdge w e sig) 0 model i a) :
    Span e sig (RunEdge w e sig) 0 model j c := by
  obtain ⟨_,_,_,_,start,_,_,entry⟩ := h.via
  exact (prior.trans (start.map fun _ _ _ _ _ step => step.1.1.toStartCheck.run)).trans
    (entry.logged.map fun _ _ _ _ _ step => step.1.run)

theorem FirstLaunch.traced (h : FirstLaunch w e sig model up i a j c) :
    ∃ k, i + 86 ≤ k ∧ k + 157 ≤ j ∧ CoveredPrefix e sig model k ∧
      Scheduled w e sig model up k (traceWith e sig model k) ∧
      FirstTrace w e sig model up k (traceWith e sig model k)
        (bump (elfEntry w.elfService)) 0x103feffc0 j c := by
  obtain ⟨k,b,lo,hi,_,ready,_,entry⟩ := h.via
  refine ⟨k,lo,hi,ready.covered,?_⟩
  rw [ready.state]
  exact ⟨ready,entry⟩

end Kernel.Proofs.Registry
