import Kernel.Proofs.ProcessFilesReply

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (AnswerWords)
open RunGuardCold (AnswerReady)
open Assembly.Slice (UserResources)
set_option autoImplicit false

def FileWords (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (j l : Nat) : Prop :=
  let s := traceWith e sig b
  ∃ t m, ∃ x : PlatformState, t < m ∧ m ≤ l ∧ ProcessView.Files.Applied s j t ∧
    Frame (UserState.Reads i) (s t).cpu.external x.cpu.external ∧
    AnswerWords i (view (s (j+1))) (s t).cpu.GPR[0] x.cpu.external ∧
    AnswerReady w e sig b (UserResources w) i (s t).cpu.GPR[0] m x

theorem FileAnswer.words {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {i : Fin 16} {j l : Nat} (h : FileAnswer w e sig b i j l) :
    FileWords w e sig b i j l := by
  obtain ⟨t,m,x,lt,le,app,fr,answer,ready⟩ := h
  exact ⟨t,m,x,lt,le,app,fr,answer.answer.words,ready⟩

end Kernel.Proofs.Direct.ProcessFiles
