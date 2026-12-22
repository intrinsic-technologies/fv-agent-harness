import Harness.Proofs.ProcessTransportBioPending
import Harness.Proofs.ServiceHttpSetup

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)
open Global

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {cfg : FilterConfig} {z : Socket} {bs rest : Bytes}
    {used n hi : Nat}

private theorem belowCopy {x : Word} {bits : Nat} {fill : Nat}
    (ch : Binary.Change s t (sndbuf.toNat + fill) hi)
    (fits : x.toNat + bits/8 ≤ sndbuf.toNat) :
    memLoad t.external x bits = memLoad s.external x bits :=
  loadAcross ch (Nat.le_trans fits (by decide))
    (.inl (Nat.le_trans fits (Nat.le_add_right _ _)))

private theorem outside {x : Word} {bits : Nat} {fill : Nat}
    (ch : Binary.Change s t (sndbuf.toNat + fill) hi)
    (write : Binary.Change t u snd_len.toNat (snd_len.toNat+8))
    (fits : x.toNat + bits/8 ≤ sndbuf.toNat)
    (off : x.toNat + bits/8 ≤ snd_len.toNat ∨ snd_len.toNat+8 ≤ x.toNat) :
    memLoad u.external x bits = memLoad s.external x bits :=
  (loadAcross write (Nat.le_trans fits (by decide)) off).trans (belowCopy ch fits)

theorem Pending.enqueue [Separate σ] (h : Pending cfg z bs rest used)
    (copied : n = count used bs.length z.q.buf.length) (sock : SocketAt s z)
    (changed : Binary.Change s t (sndbuf.toNat + z.q.buf.length) hi)
    (data : Resident t.external (bump sndbuf z.q.buf.length) ((bs.drop used).take n))
    (p : At t 0xc93) (size : gpr t 12 = BitVec.ofNat 64 n)
    (write : DataWritable t snd_len 8)
    (access : DataModel.Accessible .Memory_Read_Modify_Write t.external snd_len 8) :
    ∃ u, At u 0xc9a ∧ PutBlock t u 0xc9a snd_len (BitVec.ofNat 64 (z.q.buf.length+n)) ∧
      SocketAt u (xportSend z n) ∧ Pending cfg (xportSend z n) bs rest (used+n) := by
  have queue := sock.queue h.online
  have len := (belowCopy (x := snd_len) (bits := 64) changed (by decide)).trans queue.len
  obtain ⟨u,pu,store⟩ := p.store (op := opc93 p.wide) 0xc9a snd_len
    (memLoad t.external snd_len 64 + gpr t 12) write (by decide)
    (pinnedc93 p.wide) ⟨p.ip,write,access⟩ rfl rfl
  rw [len,size,← BitVec.ofNat_add] at store
  have delta := store.change
  obtain ⟨q,next⟩ := h.load copied queue changed data delta (readBack store rfl (by decide))
  refine ⟨u,pu,store,⟨?_,?_,?_,?_,?_,fun _ => q⟩,next⟩
  · exact (outside (x := net_stats) (bits := 64) changed delta (by decide) (by decide)).trans sock.tx
  · change StateAt u z.phase
    unfold StateAt
    rw [outside (x := Global.state) (bits := 32) changed delta (by decide) (by decide)]
    exact sock.state
  · intro a
    exact (outside (x := lport) (bits := 16) changed delta (by decide) (by decide)).trans (sock.port a)
  · intro a
    exact (outside (x := iss) (bits := 32) changed delta (by decide) (by decide)).trans (sock.iss a)
  · intro a
    rw [next.online] at a
    rcases a with a|a <;> contradiction

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
