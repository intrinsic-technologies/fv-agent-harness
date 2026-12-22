import Harness.Proofs.Controller.DriveDelta
import Harness.Proofs.Controller.Append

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

namespace Writing
variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ] {ed : Edition} {level off len count tag slot : Nat}
  {tail body token pre left right : Bytes} {mode : Bool} {ch : UInt8}
  {item : Harness.Item} {items : List Harness.Item} {call : Harness.Call}
  {keys : List Bytes} {cfg : Harness.Config}

def existing (m : σ) (x : Word) (n : Nat) : Bytes :=
  (List.range n).map fun i => memByte m (bump x i)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem existingLength (m : σ) (x : Word) (n : Nat) : (existing m x n).length = n := by
  simp [existing]

theorem present (read : DataReadable s x n) : Resident s.external x (existing s.external x n) := by
  intro i hi
  have h : i < n := by rw [existingLength] at hi; exact hi
  have ok := DataModel.accessible_present read.mem i h
  obtain ⟨b,v⟩ := Option.isSome_iff_exists.mp ok
  change PhysicalMemory.read s.external (bump x i) = some b at v
  simp only [existing,List.getElem_map,List.getElem_range,memByte,v,Option.getD_some]

theorem spaceFor (h : Appended s t d [] n) (old : Buffer s d)
    (st : Storage t) (fit : d.length+n ≤ maxRequest) :
    ∃ gap, List.length gap = n ∧ Buffer t (d ++ gap) := by
  have low : seenAddr.toNat ≤ requestAddr.toNat := by decide
  have high : requestAddr.toNat + maxRequest ≤ seenAddr.toNat+0x3450a0 := by decide
  have ptr := requestOffset old.size
  have read := st.read (bump requestAddr d.length) n (by omega) (by omega)
  have mem := present read
  have prev := h.value.bytes
  rw [after,ite_eq_left fit,List.append_nil] at prev
  refine ⟨_,existingLength _ _ n,?_,prev.append mem,?_,h.delta.read old.read,
    h.delta.write old.write,old.room.move h.delta⟩
  · rw [List.length_append,existingLength]; exact fit
  · rw [List.length_append,existingLength,h.value.count,total,ite_eq_left fit]

end Writing

end JobChannel.Controller
