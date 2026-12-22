import Harness.Proofs.ProcessTransportLoop

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 950000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {lo hi n : Nat} {vs : List Word}
    {cfg : FilterConfig} {h : Stamp} {bs : Bytes} {f : ByteArray}

structure WireReady (s : X86.State σ) (f : ByteArray) : Prop where
  buffer : gpr s 15 = txf
  length : (gpr s 14).toNat = f.size
  small : f.size ≤ 1514
  bytes : Resident s.external txf f.data.toList

theorem WireReady.below (w : WireReady s f) (d : Binary.Change s t lo hi)
    (le : txf.toNat + 1514 ≤ lo) (bound : lo ≤ 2^64) :
    Resident t.external txf f.data.toList := by
  have len : f.data.toList.length = f.size := by rw [Array.length_toList]; rfl
  exact d.resident w.bytes (by rw [len]; exact Nat.le_trans (Nat.add_le_add_left w.small _) le) bound

theorem TxIssue.packet [StackModel σ] [Separate σ]
    (q : TxIssue s t n vs) (w : WireReady s f) :
    At t 0xef3 ∧ gpr t 0 = 34 ∧ gpr t 7 = txf ∧ (gpr t 6).toNat = f.size ∧
      Resident t.external txf f.data.toList := by
  have room := q.frame.bank.free.low
  have depth := q.depth
  have small := (stackPtr s).isLt
  have : txf.toNat + 1514 ≤ Binary.floor := by decide
  exact ⟨⟨q.frame.mapped,q.frame.ready,q.frame.wide,q.frame.rip⟩,q.number,q.buffer.trans w.buffer,
    by rw [q.length]; exact w.length,w.below q.delta (by omega) (by omega)⟩

omit [DataModel σ] in
theorem txReady (p : At s 0x6cd) (fits : h.size bs ≤ 1480)
    (len : gpr s 14 = BitVec.ofNat 64 (34+h.size bs))
    (header : Resident s.external txf (link cfg h (h.size bs)))
    (body : Resident s.external (txf+34) (tcp cfg h bs)) :
    ∃ t, CertPath s t 0x6d6 ∧ Keep s t [3,15] ∧ gpr t 3 = 0 ∧
      WireReady t (JobChannel.Network.TCP.packet cfg h bs) := by
  obtain ⟨t,pt,kt,count,buf⟩ := txStart p
  refine ⟨t,pt,kt,count,buf,?_,?_,?_⟩
  · rw [kt 14 (by decide),len,BitVec.toNat_ofNat,packet_size,Nat.mod_eq_of_lt (by omega)]
  · rw [packet_size]
    omega
  · rw [pt.mem,JobChannel.Network.TCP.packet,buffer_data]
    apply header.append
    rw [link_len]
    exact body

end JobChannel.HTTPS.Agent.ServiceElf.Transport
