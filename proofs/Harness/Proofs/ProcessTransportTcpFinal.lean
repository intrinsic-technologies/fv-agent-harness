import Harness.Proofs.ProcessTransportPseudo
import Harness.Proofs.ProcessTransportInsert
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ProcessTransportWire

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP Kernel.Spec.PacketFilter

def tcpBlank (cfg : FilterConfig) (h : Stamp) (b : Bytes) :=
  tcpStart cfg h ++ [0,0] ++ tcpEnd h b

@[simp] theorem blankSize (cfg : FilterConfig) (h : Stamp) (b : Bytes) :
    (tcpBlank cfg h b).length = h.size b := by
  simp [tcpBlank,Stamp.size]
  omega

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig} {h : Stamp} {bs : Bytes}

theorem startTcpSum (access : GlobalAccess s) (fits : h.size bs ≤ 1480)
    (buffer : gpr s 15 = txf) (idx : gpr s 1 = 35)
    (size : gpr s 12 = BitVec.ofNat 64 (h.size bs))
    (length : gpr s 2 = BitVec.ofNat 64 bs.length)
    (stored : Resident s.external (txf+34) (tcpBlank cfg h bs)) :
    TcpInput s (tcpBlank cfg h bs) := by
  have bounds : 20 + h.options.length + bs.length ≤ 1480 := fits
  have sz : (gpr s 12).toNat = h.size bs := by
    rw [size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have pos : tcpPtr s = txf+34 := by rw [tcpPtr,idx,buffer]; rfl
  have even : h.options.length % 2 = 0 := by
    unfold Stamp.options
    cases h.syn <;> decide
  refine ⟨⟨by rw [pos]; exact stored,?_⟩,by rw [sz]; exact fits,by rw [idx]; decide,?_,?_⟩
  · intro i n le _ _
    rw [pos]
    rw [blankSize] at le
    exact access.read ((show NetRange (txf+34) 1480 by decide).part (Nat.le_trans le fits))
  · rw [blankSize,idx,sz]
    exact Nat.add_comm 35 _
  · rw [length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : bs.length < 2^64),blankSize,
      Stamp.size]
    omega

theorem tcpFinal [Separate σ] (p : At s 0x65a) (access : GlobalAccess s)
    (addr : AddressRegs s cfg) (fits : h.size bs ≤ 1480)
    (buffer : gpr s 15 = txf) (size : gpr s 12 = BitVec.ofNat 64 (h.size bs))
    (length : gpr s 2 = BitVec.ofNat 64 bs.length) (count : gpr s 14 = BitVec.ofNat 64 (34+h.size bs))
    (header : Resident s.external txf (link cfg h (h.size bs)))
    (stored : Resident s.external (txf+34) (tcpBlank cfg h bs)) :
    ∃ t, At t 0x6d6 ∧ CertWalk s t ∧ gpr t 3 = 0 ∧
      WireReady t (JobChannel.Network.TCP.packet cfg h bs) ∧ Keep s t [0,1,2,3,6,9,10,15] ∧
      Binary.Change s t (txf+50).toNat ((txf+50).toNat+2) := by
  obtain ⟨a,pa,va,idx,ka⟩ := pseudoStart p addr size fits
  have aa := startTcpSum (access.same pa.mem) fits ((ka 15 (by decide)).trans buffer) idx
    ((ka 12 (by decide)).trans size) ((ka 2 (by decide)).trans length)
    (cfg := cfg) (by rw [pa.mem]; exact stored)
  have bounds : 20 + h.options.length + bs.length ≤ 1480 := fits
  obtain ⟨b,pb,vb,kb⟩ := tcpCheck pa.toAt aa (by rw [blankSize,Stamp.size]; omega)
    (pseudo := pseudo cfg (h.size bs)) (by simp) va
  have path := pa.join pb
  obtain ⟨c,pc,sc⟩ := putTcp pb.toAt ((access.same path.mem).write (by decide))
  have sc' := sc.toPutBlock
  rw [vb] at sc'
  have body : Resident c.external (txf+34) (tcp cfg h bs) := by
    unfold tcp
    exact insertChecksum (by rw [path.mem]; exact stored) (by rw [tcp_start_len]; rfl)
      (by rw [tcp_start_len,tcp_end_len]; have : (txf+34).toNat + 1480 < 2^64 := by decide
          omega) sc'
  have d : Binary.Change s c (txf+50).toNat ((txf+50).toNat+2) :=
    (Binary.Change.still path.mem).then sc.change
  have first := d.resident header (by rw [link_len]; decide) (by decide)
  have nc : gpr c 14 = BitVec.ofNat 64 (34+h.size bs) := by
    rw [sc.regs,kb 14 (by decide),ka 14 (by decide),count]
  obtain ⟨t,pt,kt,zero,ready⟩ := txReady pc fits nc first body
  refine ⟨t,pt.toAt,path.walk.join (.cons sc.cert pt.walk),zero,ready,?_,d.then (.still pt.mem)⟩
  intro j free
  have ok : ∀ i : Reg, i ∉ ([0,1,2,3,6,9,10,15] : List Reg) →
      i ∉ ([3,15] : List Reg) ∧ i ∉ ([0,1,2,6] : List Reg) ∧ i ∉ ([0,1,9,10] : List Reg) := by decide
  obtain ⟨x,y,z⟩ := ok j free
  rw [kt j x,sc.regs,kb j y,ka j z]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
