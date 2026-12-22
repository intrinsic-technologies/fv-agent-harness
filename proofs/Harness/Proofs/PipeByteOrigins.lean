import Harness.Proofs.PipeTransferJournal
import Harness.Spec.Agent.Pipes

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace JobChannel.HTTPS.Agent.Pipes
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Layout
open _root_.JobChannel.Harness Harness.Spec.Runtime
variable {j : Journal} {m : Ram} {a b : Slot} {d : Pipe}
variable {r : KernelRun} {k n i t : Nat} {d : Pipe}

variable {x : UInt8}

variable {old block : Bytes}

theorem Added.notEmpty (h : Added old block i x) : block ≠ [] := by
  intro eq
  have bad := h.atByte
  rw [eq,List.getElem?_nil] at bad
  contradiction

theorem Added.earlier (h : (old ++ block)[i]? = some x) :
    old[i]? = some x ∨ Added old block i x := by
  rcases Nat.lt_or_ge i old.length with lt | ge
  · rw [List.getElem?_append_left lt] at h
    exact .inl h
  · rw [List.getElem?_append_right ge] at h
    exact .inr ⟨ge,h⟩

theorem copied (h : Added j.taken (decrease j a b) i x) :
    a.buffer.atIndex (i % chunkMax) = x := by
  obtain ⟨_,_,_,blockEq,_⟩ := delivered h.notEmpty
  obtain ⟨lo,atByte⟩ := h
  rw [blockEq] at atByte
  obtain ⟨lt,found⟩ := List.getElem?_eq_some_iff.mp atByte
  simp only [popped,Ring.peek,List.getElem_ofFn] at found
  have address : (j.view a).index (i-j.taken.length) = i % chunkMax := by
    rw [Ring.index]
    change (j.taken.length % chunkMax + _) % chunkMax = _
    rw [Nat.mod_add_mod,Nat.add_sub_of_le lo]
  rw [address] at found
  exact found

end JobChannel.HTTPS.Agent.Pipes
