import Kernel.Proofs.ProcessPipeCallRows
import Kernel.Proofs.ProcessRingsEdge

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.ProcessPipeCall
open Kernel.Proofs.Direct.ProcessRings (HeadSite Quiet ConsumeSite RowEdge)
set_option autoImplicit false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {p : Fin 16}
  {s : TraceStates} {k n t : Nat} {b a c : PlatformState} {o : StepObs}

theorem ReadRows.edge (h : ReadRows w e sig b p t a c o)
    (atA : s t = a) (atC : s (t+1) = c)
    (here : s t = traceWith e sig b t) (q : ProcessView.Rings.Pipe) :
    (Quiet s t q ∧ ¬ HeadSite s t q) ∨
    (ConsumeSite s t ∧ Consume w e sig b t q) := by
  rcases h s atA atC q with ordinary | ⟨_,hit⟩
  · exact .inl ordinary
  refine .inr ⟨?_,hit⟩
  unfold ConsumeSite
  rw [here]
  cases hit with
  | head hd _ =>
    have f := HeadStep.advance (s := traceWith e sig b) hd
    exact ⟨f.1,.inl f.2.1⟩
  | lower _ _ sub =>
    have f := CountStep.lower (s := traceWith e sig b) sub
    exact ⟨f.1,.inr f.2.1⟩

theorem ReadRows.rows (h : ReadRows w e sig b p (k+n) a c o)
    (atA : s (k+n) = a) (atC : s (k+n+1) = c)
    (here : s (k+n) = traceWith e sig b (k+n)) :
    RowEdge (Consume w e sig b) s k n := by
  intro q _
  rcases h.edge atA atC here q with quiet | read
  · exact .inl quiet
  · exact .inr (.inr (.inr read))

end Kernel.Proofs.Direct.SlotModel.SysTransition
