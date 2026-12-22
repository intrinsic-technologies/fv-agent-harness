import Harness.Proofs.ServiceHttpAppend

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Harness (literal)
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Buffer (Space Appended)
open ToolsArgs (CStringAt)

abbrev accessPtr : Word := 0x100de79a4
abbrev lengthPtr : Word := 0x100de79ac
abbrev keyPtr : Word := 0x100de79b0
def lengthLabel := literal "\r\nContent-Length: "
def separator := literal "\r\n\r\n"

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u v : X86.State σ} {pre xs key : Bytes}
    {i j k m n lo hi : Nat}

def ReadOnlyMapped (s : X86.State σ) : Prop :=
  ∀ n, 0x27000 ≤ n → n < 0x2d498 → DataReadable s (pcAt n) 1 ∧
    PhysicalMemory.read s.external (pcAt n) = some (atOffset (0x1000+n))

theorem ReadOnlyMapped.string (r : ReadOnlyMapped s) (pin : RoSlice n (xs ++ [0]))
    (clean : 0 ∉ xs) : CStringAt s (pcAt n) xs := by
  obtain ⟨lo,hi,data⟩ := pin
  have addr (i : Nat) : bump (pcAt n) i = pcAt (n+i) := by
    rw [bump,pcAt,pcAt,BitVec.ofNat_add,BitVec.add_assoc]
  refine ⟨⟨?_,?_⟩,clean⟩
  · intro i lt
    rw [addr]; exact (r _ (by omega) (by omega)).1
  · intro i lt
    rw [addr,(r (n+i) (by omega) (by omega)).2,data ⟨i,lt⟩]

theorem ReadOnlyMapped.move (r : ReadOnlyMapped s) (ch : Binary.Change s t lo hi)
    (cut : 0x10002d498 ≤ lo) : ReadOnlyMapped t := by
  intro n a b
  obtain ⟨read,val⟩ := r n a b
  have low : (pcAt n).toNat < lo := by
    change ((0x100000000 : Word) + BitVec.ofNat 64 n).toNat < lo
    rw [BitVec.toNat_add_of_lt] <;>
      simp only [show (0x100000000 : Word).toNat = 0x100000000 by rfl,BitVec.toNat_ofNat] <;> omega
  exact ⟨ch.read read,(ch.other _ (.inl low)).trans val⟩

structure KeyAt (s : X86.State σ) (key : Bytes) : Prop where
  size : (memLoad s.external lengthPtr 32).toNat = key.length
  read : DataReadable s lengthPtr 4
  bytes : ByteSource s keyPtr key
  pos : 0 < key.length
  bound : key.length ≤ 1024

theorem KeyAt.move (a : KeyAt s key) (ch : Binary.Change s t lo hi)
    (cut : 0x1013e8520 ≤ lo) (small : lo ≤ 2^64) : KeyAt t key := by
  have top : keyPtr.toNat + 1024 ≤ 0x1013e8520 := by decide
  have size := a.bound
  exact ⟨by rw [loadBefore ch _ _ (Nat.le_trans (by decide) cut) small,a.size],
    ch.read a.read,a.bytes.move ch (by omega) small,a.pos,a.bound⟩

theorem HeaderAt.moveRo (p : HeaderAt s i pre) (q : HeaderStep s t j xs)
    (r : ReadOnlyMapped s) : ReadOnlyMapped t := by
  have := p.high
  exact r.move q.change (by omega)

theorem HeaderAt.moveKey (p : HeaderAt s i pre) (q : HeaderStep s t j xs)
    (a : KeyAt s key) : KeyAt t key := by
  have := p.high
  exact a.move q.change (by omega) (by have := (stackPtr s).isLt; omega)

variable [StackModel σ] [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
