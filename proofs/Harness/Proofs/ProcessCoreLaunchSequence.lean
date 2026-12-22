import Harness.Proofs.ProcessCorePath

set_option autoImplicit false
namespace JobChannel.Controller.Compiled
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Broker.Linked.Binary
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]

inductive Sequence : X86.State σ → X86.State σ → Prop
  | nil (s : X86.State σ) : Sequence s s
  | cons {s t u : X86.State σ} : Step s t → Sequence t u → Sequence s u

variable {s t u : X86.State σ} {c : Region} {i : Nat}

theorem Sequence.join (h : Sequence s t) (k : Sequence t u) : Sequence s u := by
  induction h with
  | nil => exact k
  | cons step _ ih => exact .cons step (ih k)

theorem Sequence.walk (h : Sequence s t) : Walk s t := by
  induction h with
  | nil => exact ⟨0,.nil _⟩
  | cons step _ ih => exact (walk_one step.machine).join ih

theorem Route.sequence (h : Route c s t) : Sequence s t := by
  induction h with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons step ih

theorem Cursor.sequence (h : Cursor c s t i) : Sequence s t := h.encoded.sequence

end JobChannel.Controller.Compiled
