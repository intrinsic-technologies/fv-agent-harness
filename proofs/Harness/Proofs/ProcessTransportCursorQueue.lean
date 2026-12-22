import Harness.Proofs.ProcessTransportCursor

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport

open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.CoreTransfer JobChannel.Network.TCP JobChannel.Broker.Linked
open Global

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u v : X86.State σ} {q : Queue} {lo hi n : Nat}

theorem loadAcross (d : Binary.Change s t lo hi) {x : Word} {bits : Nat}
    (fits : x.toNat + bits/8 ≤ 2^64)
    (outside : x.toNat + bits/8 ≤ lo ∨ hi ≤ x.toNat) :
    memLoad t.external x bits = memLoad s.external x bits := by
  apply memLoad_congr
  intro i lt
  unfold memByte
  rw [d.other]
  rw [BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem bufferAcross (d : Binary.Change s t lo hi) {bs : Bytes}
    (b : Resident s.external sndbuf bs) (cap : bs.length ≤ capacity)
    (outside : sndbuf.toNat + bs.length ≤ lo ∨ hi ≤ sndbuf.toNat) :
    Resident t.external sndbuf bs := by
  have small : sndbuf.toNat + capacity ≤ 2^64 := by decide
  apply b.kept (Nat.le_refl _)
  intro i lt
  apply d.other
  rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega

theorem QueueAt.keep (h : QueueAt s q) (cap : q.buf.length ≤ capacity)
    (d : Binary.Change s t lo hi)
    (len : snd_len.toNat + 8 ≤ lo ∨ hi ≤ snd_len.toNat)
    (seq : snd_una.toNat + 4 ≤ lo ∨ hi ≤ snd_nxt.toNat)
    (buf : sndbuf.toNat + q.buf.length ≤ lo ∨ hi ≤ sndbuf.toNat) :
    QueueAt t q := by
  have adj : snd_nxt.toNat + 4 = snd_una.toNat := by decide
  refine ⟨?_,?_,?_,bufferAcross d h.buf cap buf⟩
  · exact (loadAcross (x := snd_una) (bits := 32) d (by decide) (by change snd_una.toNat + 4 ≤ lo ∨ _; omega)).trans h.una
  · exact (loadAcross (x := snd_nxt) (bits := 32) d (by decide) (by change snd_nxt.toNat + 4 ≤ lo ∨ _; omega)).trans h.nxt
  · exact (loadAcross (x := snd_len) (bits := 64) d (by decide) len).trans h.len

theorem QueueAt.load (h : QueueAt s q) (cap : q.buf.length + n ≤ capacity)
    (input : n ≤ q.pending.length)
    (copied : Binary.Change s t (sndbuf.toNat + q.buf.length) hi)
    (new : Resident t.external (bump sndbuf q.buf.length) (q.pending.take n))
    (stored : Binary.Change t u snd_len.toNat (snd_len.toNat+8))
    (len : memLoad u.external snd_len 64 = BitVec.ofNat 64 (q.buf.length+n)) :
    QueueAt u (q.load n) := by
  have first := h.keep (by omega) copied
    (.inl (Nat.le_trans (show snd_len.toNat + 8 ≤ sndbuf.toNat by decide) (Nat.le_add_right _ _)))
    (.inl (Nat.le_trans (show snd_una.toNat + 4 ≤ sndbuf.toNat by decide) (Nat.le_add_right _ _)))
    (.inl (Nat.le_refl _))
  have size : (q.buf ++ q.pending.take n).length = q.buf.length + n := by
    rw [List.length_append,List.length_take,Nat.min_eq_left input]
  unfold Queue.load
  rw [Nat.min_eq_left (show n ≤ capacity - q.buf.length by omega)]
  refine ⟨(loadAcross (x := snd_una) (bits := 32) stored (by decide) (.inr (by decide))).trans first.una,
    (loadAcross (x := snd_nxt) (bits := 32) stored (by decide) (.inr (by decide))).trans first.nxt,?_,
    bufferAcross stored (first.buf.append new) (by rw [size]; exact cap) (.inr (by decide))⟩
  change memLoad u.external snd_len 64 = BitVec.ofNat 64 (q.buf ++ q.pending.take n).length
  rw [size,len]

private theorem QueueAt.setNext (h : QueueAt s q) (cap : q.buf.length ≤ capacity)
    (d : Binary.Change s t snd_nxt.toNat (snd_nxt.toNat+4)) {next : UInt32}
    (value : memLoad t.external snd_nxt 32 = next.toBitVec) :
    QueueAt t { q with nxt := next } :=
  ⟨(loadAcross (x := snd_una) (bits := 32) d (by decide) (.inr (by decide))).trans h.una, value,
   (loadAcross (x := snd_len) (bits := 64) d (by decide) (.inl (by decide))).trans h.len,
   bufferAcross d h.buf cap (.inr (by decide))⟩

theorem QueueAt.advance (h : QueueAt s q) (cap : q.buf.length ≤ capacity)
    (d : Binary.Change s t snd_nxt.toNat (snd_nxt.toNat+4)) (mss wnd : UInt16)
    (value : memLoad t.external snd_nxt 32 =
      memLoad s.external snd_nxt 32 + BitVec.ofNat 32 (q.count mss wnd)) :
    QueueAt t (q.advance mss wnd) := by
  apply h.setNext cap d
  rw [value,h.nxt]
  rfl

theorem QueueAt.rewind (h : QueueAt s q) (cap : q.buf.length ≤ capacity)
    (d : Binary.Change s t snd_nxt.toNat (snd_nxt.toNat+4))
    (value : memLoad t.external snd_nxt 32 = memLoad s.external snd_una 32) :
    QueueAt t q.rewind :=
  h.setNext cap d (value.trans h.una)

theorem QueueAt.ack (h : QueueAt s q) (cap : q.buf.length ≤ capacity) (ack : UInt32)
    (valid : ¬ (distance q.una ack = 0 ∨ q.flight < distance q.una ack))
    (copy : Binary.Change s t sndbuf.toNat hi)
    (moved : Resident t.external sndbuf (q.buf.drop (distance q.una ack)))
    (shrink : Binary.Change t u snd_len.toNat (snd_len.toNat+8))
    (len : memLoad u.external snd_len 64 = BitVec.ofNat 64 (q.buf.length - distance q.una ack))
    (set : Binary.Change u v snd_una.toNat (snd_una.toNat+4))
    (una : memLoad v.external snd_una 32 = ack.toBitVec) :
    QueueAt v (q.ack ack) := by
  have size : (q.buf.drop (distance q.una ack)).length ≤ capacity := by
    rw [List.length_drop]
    omega
  have nx : memLoad t.external snd_nxt 32 = q.nxt.toBitVec :=
    (loadAcross (x := snd_nxt) (bits := 32) copy (by decide) (.inl (by decide))).trans h.nxt
  have nx' : memLoad u.external snd_nxt 32 = q.nxt.toBitVec :=
    (loadAcross (x := snd_nxt) (bits := 32) shrink (by decide) (.inr (by decide))).trans nx
  have kept := bufferAcross shrink moved size (.inr (by decide))
  unfold Queue.ack
  rw [ite_eq_right valid]
  refine ⟨una,(loadAcross (x := snd_nxt) (bits := 32) set (by decide) (.inl (by decide))).trans nx',?_,
    bufferAcross set kept size (.inr (by decide))⟩
  change memLoad v.external snd_len 64 =
    BitVec.ofNat 64 (q.buf.drop (distance q.una ack)).length
  rw [List.length_drop]
  exact (loadAcross (x := snd_len) (bits := 64) set (by decide) (.inl (by decide))).trans len

end JobChannel.HTTPS.Agent.ServiceElf.Transport
