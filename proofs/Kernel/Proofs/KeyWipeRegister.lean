import Kernel.Proofs.KeyWipePairRet
import Kernel.Proofs.NicExecLive
import Kernel.Proofs.EgressRunRegisters

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a c : PlatformState} {k : Nat} {o : StepObs}

theorem WipeCheck.register (h : WipeCheck w e sig k a c o) :
    EgressRun.RegisterStep e sig k a c o := by
  constructor
  · rw [h.tracked.quiet.2.2]
    intro _ hit
    contradiction
  have quiet (q : NicExec.Quiet w e sig k a c o) :
      ∃ m, retiredMemory e (raiseSignal (sig k) a) = some m ∧
        Frame NicBar.ConfigBytes a.cpu.external m := by
    obtain ⟨m,ret,fr⟩ := q.retired
    exact ⟨m,ret,fr.mono fun _ hp => .inr (hp.bar _)⟩
  rcases h with step | ret
  · cases step with
    | store s =>
      obtain ⟨_,iss,_⟩ := s.actual
      have fr := iss.frame
      rw [(raised_fields _ _).2.2.2.2.1] at fr
      refine ⟨_,iss.uniform.1.ram,fr.mono ?_⟩
      intro p hp irq
      rw [InterruptFrame.inside] at irq
      unfold NicBar.ConfigBytes Window at hp
      omega
    | enter pre trip => exact quiet (.enter pre trip)
    | leave trip => exact quiet (.leave trip)
  · exact quiet (.issue ip208c85 ret)

end Kernel.Proofs.Direct.KeyHandoff
