import Harness.Proofs.ProcessTransportPushIdle
import Harness.Proofs.ProcessTransportRoom
import Harness.Proofs.ProcessTransportCursorSegment

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP Kernel.Spec.PacketFilter
open _root_.Harness.Proofs.Headline.Transport (Socket Peer)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {q : Queue}
    {cfg : FilterConfig} {z : Socket} {peer : Peer}

def dataStamp (z : Socket) (peer : Peer) : Stamp :=
  ⟨z.seed.port,z.frames.length,z.q.nxt.toNat,peer.rcvNxt.toNat,24,peer.window⟩

structure PushRegs (s : X86.State σ) (q : Queue) (peer : Peer) : Prop where
  seq : dword s 7 = q.nxt.toBitVec
  flags : gpr s 6 = 24
  data : gpr s 2 = bump Global.sndbuf q.flight
  len : (gpr s 1).toNat = q.count peer.peerMss peer.peerWnd

omit [DataModel σ] in
theorem pushArgs (p : At s 0xd65) (seq : dword s 7 = q.nxt.toBitVec)
    (base : gpr s 12 = Global.sndbuf) (offset : (gpr s 2).toNat = q.flight)
    (count : (gpr s 14).toNat = q.count peer.peerMss peer.peerWnd) :
    ∃ t, CertPath s t 0xd70 ∧ Keep s t [1,2,6] ∧ PushRegs t q peer := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opd65 p.wide) 0xd68 2
    (gpr s 2 + gpr s 12) (pinnedd65 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opd68 p.wide) 0xd6d 6 24
    (pinnedd68 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := opd6d p.wide) 0xd70 1 (gpr b 14)
    (pinnedd6d p.wide) pb.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,gb,ga,setReg,free.1,free.2.1,free.2.2,ite_false]
  · unfold dword; rw [gt,gb,ga]; exact seq
  · rw [gt,gb]; rfl
  · rw [gt,gb,ga]
    change gpr s 2 + gpr s 12 = _
    rw [base,BitVec.add_comm,bump,← offset,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · rw [gt,gb,ga]; exact count

omit [Bindings] in
private theorem dataBits (v : UInt32) : BitVec.ofNat 32 v.toNat = v.toBitVec := by
  rw [← UInt32.toNat_toBitVec,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem pushPacket (g : GlobalAccess s) (socket : SocketAt s z) (online : z.phase = .online)
    (params : PeerAt s peer) (regs : PushRegs s z.q peer)
    (cap : z.q.buf.length ≤ capacity) (live : z.q.flight ≤ z.q.buf.length)
    (positive : 0 < z.q.count peer.peerMss peer.peerWnd) :
    let body := z.q.bytes peer.peerMss peer.peerWnd
    SendArgs s (dataStamp z peer) body ∧ StampAt s (dataStamp z peer) ∧
      Segment cfg z (.send peer) (JobChannel.Network.TCP.packet cfg (dataStamp z peer) body) := by
  have active : z.phase ≠ .idle := by simp [online]
  have fit : (z.q.bytes peer.peerMss peer.peerWnd).length ≤ 1460 := by
    rw [QueueAt.lengthBytes]
    unfold Queue.count
    omega
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨socket.port active,socket.tx,?_,params.size,params.window⟩,
    Segment.data online peer positive⟩
  · exact regs.seq.trans (dataBits _).symm
  · rw [dword,regs.flags]; rfl
  · rw [QueueAt.lengthBytes,← regs.len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  · unfold Stamp.size Stamp.options Stamp.syn dataStamp
    simp only [show ((24 : UInt8) &&& 2 != 0) = false by decide, Bool.false_eq_true,
      ite_false,List.length_nil,Nat.add_zero]
    omega
  · intro _
    rw [regs.data]
    have within : z.q.flight + (z.q.bytes peer.peerMss peer.peerWnd).length ≤ capacity := by
      rw [QueueAt.lengthBytes]
      unfold Queue.count
      omega
    have area : NetRange Global.sndbuf capacity := by decide
    refine ⟨g.source ((socket.queue online).bytes live _ _) (area.part within),?_⟩
    have endBuf : Global.sndbuf.toNat + capacity ≤ txf.toNat := by decide
    have := txf.isLt
    rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
  · rw [ite_eq_right (show (dataStamp z peer).flags &&& 16 ≠ 0 from
      (by decide : (24 : UInt8) &&& 16 ≠ 0))]
    exact (dataBits _).trans params.rcvNxt.symm

end JobChannel.HTTPS.Agent.ServiceElf.Transport
