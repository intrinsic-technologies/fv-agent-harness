import Kernel.Proofs.ProcessExecValidateSpec

namespace Kernel.Proofs.Direct.ProcessFiles.Exec.Validation
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.ProcessRun.ExecPre (PreCheckS)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
  {c d : PlatformState} {k t : Nat}

theorem spanPool (path : Span e sig (Preserves P) k c t d) :
    Frame c6iMetalLayout.ramfsPool.contains c.cpu.external d.cpu.external :=
  path.fold (fun _ y => Frame c6iMetalLayout.ramfsPool.contains c.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit => prev.trans hit.2.2

variable [Kernel.Proofs.NetworkConfig]

theorem compose (vectors : Vectors) (elf : Elf) : Validate := by
  intro w e sig i a u k c hw he handler slot route tables mem pool args
  obtain ⟨n,part⟩ := vectors (k := k) hw he handler slot route args
  suffices ∃ m, Ordinary.Cost e sig (Preserves (PreCheckS i w e sig))
      (n+m) k c (Decision w e i u) by
    obtain ⟨m,plan⟩ := this
    refine ⟨_,Ordinary.Cost.weaken (Ordinary.Cost.map (Ordinary.Cost.history plan) ?_) ?_⟩
    · exact fun _ _ _ _ _ hit => ⟨hit.1,hit.2.1⟩
    · exact fun out => ⟨out.2.2,spanPool out.1⟩
  apply Ordinary.Cost.bindVariable (Ordinary.Cost.map (Ordinary.Cost.history part)
    (Q := Preserves (PreCheckS i w e sig)) fun _ _ _ _ _ hit => ⟨.inl hit.1,hit.2⟩)
  rintro t d ⟨path,_,done|source⟩
  · exact ⟨0,Ordinary.Cost.here done⟩
  have backed : HighCopy.PoolBacked d.cpu.external := by
    intro p hp
    change (peek d.cpu.external p).isSome = true
    rw [spanPool path p hp]
    exact pool p hp
  exact elf hw he slot route tables
    (PreCheckS.memory hw mem (path.map fun _ _ _ _ _ hit => hit.1)) backed source

end Kernel.Proofs.Direct.ProcessFiles.Exec.Validation
