import Harness.Proofs.Transfer.Sound

set_option autoImplicit false
namespace JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate _root_.JobChannel.Harness
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

variable [DataModel σ]
variable {origin : X86.State σ} {p : Pipe} {a : Word} {d b : Bytes} {rs : List Signal}
variable {out : Transfer}

structure Point (σ : Type) where
  cpu : X86.State σ
  sent : Bytes
  left : Bytes
  rest : List Signal

variable {z : Point σ}

def Front (origin : X86.State σ) (p : Pipe) (a : Word)
    (s : X86.State σ) (d b : Bytes) (rs : List Signal) : Prop :=
  (¬ TrapPc s.RIP → s.RIP ≠ stackTop origin →
    ∃ t out, Internal s t ∧ Runs origin p a t d b rs out) ∧
  (TrapPc s.RIP → Request origin p a s d b ∧
    match rs with
    | [] => True
    | .park :: rest => ∃ out, Runs origin p a s d b rest out
    | .reply v :: rest =>
      ∀ t, Reply origin p a d.length b.length s t v (b.take (copied s v)) →
        ∃ out, Runs origin p a t (d ++ b.take (copied s v)) (b.drop (copied s v)) rest out)

theorem Runs.front (h : Runs origin p a s d b rs out) (c : Caller origin) :
    Front origin p a s d b rs := by
  induction h with
  | user path next ih =>
    cases path with
    | nil => exact ih
    | cons step tail =>
      exact ⟨fun _ _ => ⟨_,_,step,.user tail next⟩,
        fun atCall => ((internalSafe c step).1 atCall).elim⟩
  | complete exit _ | failed exit _ =>
    exact ⟨fun _ ne => (ne exit.rip).elim,fun hp => (atReturn c exit.rip hp).elim⟩
  | waiting call =>
    exact ⟨fun no _ => (no call.trap.pc_is_call).elim, fun _ => ⟨call,trivial⟩⟩
  | park call next _ =>
    exact ⟨fun no _ => (no call.trap.pc_is_call).elim, fun _ => ⟨call,_,next⟩⟩
  | reply call amount next _ =>
    refine ⟨fun no _ => (no call.trap.pc_is_call).elim, fun _ => ⟨call,?_⟩⟩
    intro t k
    rw [call.trap.copied,← amount] at k ⊢
    exact ⟨_,next t k⟩

variable [StackModel σ]

end JobChannel.CoreTransfer
