import Harness.Proofs.ProcessTransportBioCount
import Harness.Proofs.ProcessTransportCursorQueue
import Harness.Proofs.Broker.FillSuffix

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.CoreTransfer JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

structure Pending (cfg : FilterConfig) (z : Socket) (bs rest : Bytes) (used : Nat) : Prop where
  reach : Reach cfg z
  online : z.phase = .online
  cap : z.q.buf.length ≤ capacity
  done : used ≤ bs.length
  suffix : z.q.pending = bs.drop used ++ rest

variable {cfg : FilterConfig} {z z' : Socket} {bs rest : Bytes} {used n : Nat}

theorem Pending.fresh (h : Reach cfg z) (live : z.phase = .online)
    (room : z.q.buf.length ≤ capacity) (empty : z.q.pending = []) (bs : Bytes) :
    Pending cfg (offer z bs) bs [] 0 := by
  refine ⟨Reach.next (.callback bs) h live,live,room,Nat.zero_le _,?_⟩
  change z.q.pending ++ bs = bs.drop 0 ++ []
  rw [empty,List.nil_append,List.drop_zero,List.append_nil]

theorem Pending.retry (h : Pending cfg z bs [] 0) :
    Pending cfg (offer z bs) bs bs 0 := by
  refine ⟨Reach.next (.callback bs) h.reach h.online,h.online,h.cap,h.done,?_⟩
  change z.q.pending ++ bs = bs.drop 0 ++ bs
  rw [h.suffix,List.append_nil]

theorem Pending.resume (h : Pending cfg z bs rest used)
    (next : Reach cfg z') (phase : z'.phase = .online)
    (room : z'.q.buf.length ≤ capacity) (same : z'.q.pending = z.q.pending) :
    Pending cfg z' bs rest used :=
  ⟨next,phase,room,h.done,same.trans h.suffix⟩

theorem Pending.finished (h : Pending cfg z bs rest used) (endAt : bs.length ≤ used) :
    z.q.pending = rest := by
  rw [h.suffix,List.drop_eq_nil_of_le endAt,List.nil_append]

theorem Pending.progress (h : Pending cfg z bs rest used)
    (copied : n = count used bs.length z.q.buf.length) :
    z.q.buf.length + n ≤ capacity ∧ n ≤ (bs.drop used).length ∧ n ≤ z.q.pending.length ∧
    z.q.pending.take n = (bs.drop used).take n ∧
    Pending cfg (xportSend z n) bs rest (used+n) := by
  have cap := h.cap
  have done := h.done
  unfold count at copied
  have inside : n ≤ (bs.drop used).length := by rw [List.length_drop]; omega
  have space : n ≤ capacity - z.q.buf.length := by omega
  have input : n ≤ z.q.pending.length := by rw [h.suffix,List.length_append]; omega
  refine ⟨by omega,inside,input,by rw [h.suffix,List.take_append_of_le_length inside],
    .next (.copy n) h.reach h.online,h.online,?_,by omega,?_⟩
  · change (z.q.load n).buf.length ≤ capacity
    simp only [Queue.load,List.length_append,List.length_take]
    omega
  · change (z.q.load n).pending = bs.drop (used+n) ++ rest
    simp only [Queue.load,Nat.min_eq_left space,h.suffix,List.drop_append_of_le_length inside,
      List.drop_drop]

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {hi : Nat} {ptr : Word}

theorem Pending.load (h : Pending cfg z bs rest used)
    (copied : n = count used bs.length z.q.buf.length) (q : QueueAt s z.q)
    (changed : Binary.Change s t (Global.sndbuf.toNat + z.q.buf.length) hi)
    (data : Resident t.external (bump Global.sndbuf z.q.buf.length) ((bs.drop used).take n))
    (stored : Binary.Change t u Global.snd_len.toNat (Global.snd_len.toNat+8))
    (len : memLoad u.external Global.snd_len 64 = BitVec.ofNat 64 (z.q.buf.length+n)) :
    QueueAt u (xportSend z n).q ∧ Pending cfg (xportSend z n) bs rest (used+n) := by
  obtain ⟨room,_,input,bytes,next⟩ := h.progress copied
  exact ⟨q.load room input changed (by rw [bytes]; exact data) stored len,next⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
