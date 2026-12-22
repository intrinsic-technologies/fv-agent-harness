import Kernel.Proofs.ProcessSwitchScalar

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
set_option autoImplicit false

def ServiceCallResume (s : TraceStates) (i : Fin 16) (j l : Nat) : Prop :=
  (ProcessView.Registers s j l ∧ Simd (s j) (s l) ∧
    if ProcessView.nr s j ∈ [18,19,20] then ProcessView.VmResume s i j l
    else ProcessView.Frame i (s j) (s l) (ProcessView.output (s j) i)) ∨
  (ProcessView.nr s j = 23 ∧ ProcessView.Fresh (s l) (s l).cpu.RIP (s l).cpu.GPR[4] ∧
    ∃ t, j < t ∧ t < l ∧ (s t).cpu.RIP = ProcessView.link.execCloexecPc ∧
      (s t).cpu.GPR[7] = Transport.proc ProcessView.link i)

def ServiceResumeAt (a : KernelArtifact) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j l : Nat) : Prop :=
  let s := traceWith e sig b
  l = j+1 ∨
  (NmiDeliveredAt e sig b j ∧ l = j+2 ∧ ResumesAs (s j).cpu (s l).cpu ∧
    (s l).cpu.RFLAGS = expectedNmiSavedRflags (s j).cpu ∧ ProcessView.Unchanged i (s j) (s l)) ∨
  (ProcessView.Call a s i j ∧ ServiceCallResume s i j l)

theorem Simd.ofFull {x y : PlatformState} (fp : ProcessView.FloatingPoint x y) :
    Simd x y :=
  ⟨fp.xmm,fp.mxcsr⟩

theorem ServiceCallResume.ofFull {s : TraceStates} {i : Fin 16} {j l : Nat}
    (full : ProcessView.CallResume s i j l) : ServiceCallResume s i j l := by
  rcases full with ⟨regs,fp,_,frame⟩ | exec
  · exact .inl ⟨regs,Simd.ofFull fp,frame⟩
  exact .inr exec

theorem ServiceResumeAt.ofFull {a : KernelArtifact} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {j l : Nat}
    (full : ProcessView.Resume a e sig b i j l) : ServiceResumeAt a e sig b i j l := by
  rcases full with now | nmi | ⟨call,back⟩
  · exact .inl now
  · exact .inr (.inl nmi)
  exact .inr (.inr ⟨call,ServiceCallResume.ofFull back⟩)

end Kernel.Proofs.Direct.ProcessSwitch
