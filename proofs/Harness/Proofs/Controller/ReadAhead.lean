import Harness.Proofs.Controller.InboxPull

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Controller
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}

namespace Inbox
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {pipe : Harness.Pipe} {rs : List Signal} {out : Harness.Transfer} {z : Stop σ}
open _root_.JobChannel.Harness.Traffic
variable {c c' c₀ : Harness.Traffic.Channel} {seen input rest : Bytes} {ring : Harness.Ring}
open _root_.JobChannel.Harness.Isolation
variable {f : Flow} {sent offered : Bytes} {fd : Nat}
variable {w : X86.State σ} {unused : List Signal} {back : Bool}
variable {slot : Nat} {extra : List Signal}

def ReadAhead (input seen data : Bytes) : Prop :=
  ∃ pad : Bytes, seen ++ data <+: input ++ pad

omit [Bindings] in
theorem readAhead (ok : seen <+: input) (n : Nat) : ∃ data, ReadAhead input seen data ∧
    data.length = n := by
  obtain ⟨rest,rfl⟩ := ok
  let pad : Bytes := List.replicate n 0
  refine ⟨(rest ++ pad).take n,⟨pad,?_⟩,?_⟩
  · rw [List.append_assoc,List.prefix_append_right_inj]
    exact List.take_prefix _ _
  · simp [List.length_take,pad]

omit [Bindings] in
theorem ReadAhead.drop (a : ReadAhead input (seen ++ d) data) (n : Nat) :
    ReadAhead input (seen ++ (d ++ data.take n)) (data.drop n) := by
  simpa only [ReadAhead,List.append_assoc,List.take_append_drop] using a

omit [Bindings] in
theorem ReadAhead.actual (a : ReadAhead input seen data)
    (h : seen ++ raw <+: input) (n : raw.length ≤ data.length) :
    raw = data.take raw.length := by
  obtain ⟨pad,match_⟩ := a
  have le : (seen ++ raw).length ≤ (seen ++ data).length := by
    simp only [List.length_append]; omega
  have same := List.prefix_of_prefix_length_le (List.prefix_append_of_prefix h) match_ le
  exact List.prefix_iff_eq_take.mp ((List.prefix_append_right_inj _).mp same)

end Inbox

end JobChannel.Controller
