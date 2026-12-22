import Harness.Proofs.ServiceHttpBuffer
import Harness.Proofs.ServiceHttpLower
import Harness.Proofs.Broker.FillSuffix

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

abbrev atPtr : Word := 0x10016467c
abbrev endPtr : Word := 0x100164680
abbrev metaPtr : Word := 0x100164684

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {xs : Bytes}
    {i j n lo hi : Nat} {ra : Word} {idx : BitVec 32} {c : UInt8}

def current (s : X86.State σ) := memLoad s.external atPtr 32
def blockEnd (s : X86.State σ) := memLoad s.external endPtr 32

structure BlockSpace (s : X86.State σ) : Prop where
  readAt : DataReadable s atPtr 4
  readEnd : DataReadable s endPtr 4
  writeAt : DataWritable s atPtr 4
  writeEnd : DataWritable s endPtr 4
  block : WritableRange s inBuf 16384
  bytes : ∀ i, i < 16384 → DataReadable s (bump inBuf i) 1

theorem BlockSpace.move (r : BlockSpace s) (ch : Binary.Change s t lo hi) : BlockSpace t :=
  ⟨ch.read r.readAt,ch.read r.readEnd,ch.write r.writeAt,ch.write r.writeEnd,
    r.block.move ch,fun i lt => ch.read (r.bytes i lt)⟩

structure InputTail (s : X86.State σ) (idx : BitVec 32) (xs : Bytes) : Prop where
  size : idx.toNat + xs.length = (blockEnd s).toNat
  bound : (blockEnd s).toNat ≤ 16384
  src : ByteSource s (bump inBuf idx.toNat) xs

abbrev ReadAhead (s : X86.State σ) (xs : Bytes) := InputTail s (current s) xs

theorem InputTail.same (h : InputTail s idx xs) (e : t.external = s.external) :
    InputTail t idx xs :=
  ⟨by rw [blockEnd,e]; exact h.size,by rw [blockEnd,e]; exact h.bound,
    ⟨fun i lt => (h.src.read i lt).of_external_eq e,by rw [e]; exact h.src.data⟩⟩

theorem InputTail.endTest (h : InputTail s idx xs) : idx = blockEnd s ↔ xs = [] := by
  have := h.size
  rw [← BitVec.toNat_inj,← List.length_eq_zero_iff]
  omega

theorem InputTail.move (h : InputTail s idx xs) (ch : Binary.Change s t lo hi)
    (high : endPtr.toNat+4 ≤ lo) (small : lo ≤ 2^64) : InputTail t idx xs := by
  have room := h.bound
  have size := h.size
  have addr : (bump inBuf idx.toNat).toNat = inBuf.toNat + idx.toNat := by
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat,
      show inBuf.toNat = 0x10016067c by rfl] <;> omega
  have cut : inBuf.toNat + 16384 ≤ endPtr.toNat := by decide
  have eq : blockEnd t = blockEnd s := loadBefore ch _ _ high small
  exact ⟨by rw [eq]; exact size,by rw [eq]; exact room,h.src.move ch (by omega) small⟩

variable [Separate σ]

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
