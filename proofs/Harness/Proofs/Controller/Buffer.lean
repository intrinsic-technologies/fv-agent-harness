import Harness.Proofs.Controller.AppendCore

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

variable {img : ByteArray} {code : Region} {i j n k lo hi pos : Nat}
  {origin a b root : X86.State σ} {x y v : Word} {d data raw : Bytes} {vs : List Word}
variable [DataModel σ]

def bufferEnd := requestAddr.toNat + maxRequest

structure Buffer (s : X86.State σ) (d : Bytes) : Prop where
  size : d.length ≤ maxRequest
  bytes : Resident s.external requestAddr d
  used : memLoad s.external usedAddr 32 = word32 d.length
  read : DataReadable s usedAddr 4
  write : DataWritable s usedAddr 4
  room : Span s requestAddr maxRequest

theorem load32Below (ch : Binary.Change s t lo hi) (a : x.toNat+4 ≤ lo)
    (small : lo ≤ 2^64) : memLoad t.external x 32 = memLoad s.external x 32 := by
  apply memLoad_congr
  intro j lt
  have hj : j < 4 := lt
  unfold memByte
  rw [ch.other]
  left
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem Buffer.later (h : Buffer s d) (ch : Binary.Change s t lo hi) (low : bufferEnd ≤ lo)
    (small : lo ≤ 2^64) : Buffer t d := by
  have pos : usedAddr.toNat+4 ≤ bufferEnd := by decide
  have fit : requestAddr.toNat+d.length ≤ lo := Nat.le_trans (Nat.add_le_add_left h.size _) low
  exact ⟨h.size,ch.resident h.bytes fit small,
    (load32Below ch (Nat.le_trans pos low) small).trans h.used,
    ch.read h.read,ch.write h.write,h.room.move ch⟩

theorem Buffer.arguments (h : Buffer s d) (src : gpr s 7 = x) (len : dword s 6 = word32 n)
    (small : n < 2^32) : Arguments s x d.length n :=
  ⟨src,len,small,h.size,h.read,h.used⟩

theorem Buffer.update (h : Buffer s d) (ch : Binary.Change s t lo hi)
    (ok : Assembled t d raw raw.length) : Buffer t (after d raw raw.length) := by
  refine ⟨?_,ok.bytes,?_,ch.read h.read,ch.write h.write,h.room.move ch⟩
  · rw [after]
    split
    · rw [List.length_append]; assumption
    · exact h.size
  · rw [ok.count,after,total]
    split <;> simp only [List.length_append]

theorem Fragment.later (h : Fragment s x pos n raw) (ch : Binary.Change s t lo hi)
    (apart : x.toNat + raw.length ≤ lo ∨ hi ≤ x.toNat ∧ x.toNat+raw.length ≤ 2^64)
    (small : lo ≤ 2^64) : Fragment t x pos n raw := by
  refine ⟨h.size,⟨fun j lt => ch.read (h.source.read j lt),?_⟩,h.apart⟩
  rcases apart with left | right
  · exact ch.resident h.source.data left small
  · exact aboveBytes ch right.1 right.2 h.source.data

end JobChannel.Controller
