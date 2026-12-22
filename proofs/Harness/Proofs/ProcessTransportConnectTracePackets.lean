import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessTransportConnectTraceEntry
import Harness.Proofs.ProcessTransportConnectPackets

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
attribute [local instance] SiteScope.noFill
local notation "Fr" => Launch.Machine.Frame
open JobChannel.Network.TCP

variable {s t : Slot.CPU} {i j n : Nat} {vs : List Word}
    {cfg : FilterConfig} {sock : Socket} {peer : Peer}

private theorem protectedEnterControl (p : Fr s i (n+1) vs) (q : ProtectedPath s t j)
    (high : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat)
    (ret : Nat) (seq : BitVec 32) (flags : Word) (disp : BitVec 32)
    (pin : Slice image j (encodeCallRel32 disp))
    (target : branchTarget (pcAt j) 5 (disp.signExtend 64) = pcAt 0x3f4)
    (addr : pcAt j + 5 = pcAt ret)
    (cert : DataWritable t (pushAddr t) 8 → ∀ {u}, Pushed t u 0x3f4 (pcAt ret) → CertStep t u)
    (args : gpr t = setReg (setReg (setReg (setReg (gpr s) 7 (seq.setWidth 64))
      6 flags) 2 0) 1 0) :
    ∃ u, ProtectedWalk s u ∧ ControlCall s u n vs ret seq flags := by
  have sp : stackPtr t = stackPtr s := by change gpr t 4 = _; rw [args]; rfl
  have r : Fr t j (n+1) vs := ⟨q.mapped,p.wide,q.ready,q.ip,p.bank.same sp q.mem⟩
  obtain ⟨u,e⟩ := q.toAt.call r.bank.room 0x3f4 ret disp pin target addr (by decide)
  obtain ⟨f,d,c⟩ := Clock.pushedFrame r e
  rw [sp] at c
  have path := q.safe.join
    (protectedPush (cert r.bank.room e) e (by rw [sp]; exact high) (by decide))
  refine ⟨u,path,CleanProtectedWalk.forgetWalk path.walk,f,?_,?_,?_,?_,?_,?_,(Binary.Change.still q.mem).then c⟩
  · rw [e.keep 7 (by decide),args]; rfl
  · rw [e.keep 6 (by decide),args]; rfl
  · rw [e.keep 2 (by decide),args]; rfl
  · rw [e.keep 1 (by decide),args]; rfl
  · rw [← sp]; exact d.rsp
  · intro k free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [e.keep k (by simpa only [List.mem_singleton] using free.2.2.1),args]
    simp only [setReg,free.1,free.2.1,free.2.2.2.1,free.2.2.2.2,ite_false]

theorem protectedSynCall (p : Fr s 0x37e (n+1) vs) (rd : DataReadable s 0x10002f29c 4)
    (high : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ t, ProtectedWalk s t ∧ ControlCall s t n vs 0x392 (memLoad s.external 0x10002f29c 32) 2 := by
  have h : At s 0x37e := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := op37e p.wide) 0x384 7
    ((memLoad s.external 0x10002f29c 32).setWidth 64) (pinned37e p.wide) ⟨h.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op384 p.wide) 0x389 6 2
    (pinned384 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op389 p.wide) 0x38b 2
    ((dword b 2 ^^^ dword b 2).setWidth 64) (pinned389 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := op38b p.wide) 0x38d 1
    ((dword c 1 ^^^ dword c 1).setWidth 64) (pinned38b p.wide) pc.ip rfl rfl
  apply protectedEnterControl p pt high 0x392 _ 2 0x62 (pinned38d p.wide) rfl rfl
  · intro room u call
    exact CertStep.ofStep pt.toAt (op38d p.wide) ⟨pt.ip,room⟩
      (pinned38d p.wide) (by decide) (by rw [call.rip]; decide) call.step
  rw [gt,gc,gb,ga,BitVec.xor_self,BitVec.xor_self]; rfl

theorem protectedFinCall (p : Fr s 0xbfd (n+1) vs) (rd : DataReadable s 0x10002f2bc 4)
    (high : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ t, ProtectedWalk s t ∧ ControlCall s t n vs 0xc11 (memLoad s.external 0x10002f2bc 32) 17 := by
  have h : At s 0xbfd := ⟨p.mapped,p.ready,p.wide,p.rip⟩
  obtain ⟨a,pa,ga⟩ := (ProtectedPath.start h).edit (op := opbfd p.wide) 0xc03 7
    ((memLoad s.external 0x10002f2bc 32).setWidth 64) (pinnedbfd p.wide) ⟨h.ip,rd⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opc03 p.wide) 0xc08 6 17
    (pinnedc03 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opc08 p.wide) 0xc0a 2
    ((dword b 2 ^^^ dword b 2).setWidth 64) (pinnedc08 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := opc0a p.wide) 0xc0c 1
    ((dword c 1 ^^^ dword c 1).setWidth 64) (pinnedc0a p.wide) pc.ip rfl rfl
  apply protectedEnterControl p pt high 0xc11 _ 17 0xfffff7e3 (pinnedc0c p.wide) rfl rfl
  · intro room u call
    exact CertStep.ofStep pt.toAt (opc0c p.wide) ⟨pt.ip,room⟩
      (pinnedc0c p.wide) (by decide) (by rw [call.rip]; decide) call.step
  rw [gt,gc,gb,ga,BitVec.xor_self,BitVec.xor_self]; rfl

private theorem toBits (v : UInt32) : BitVec.ofNat 32 v.toNat = v.toBitVec := by
  rw [← UInt32.toNat_toBitVec,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem protectedEnterSyn (p : Fr s 0x37e (n+20) vs)
    (a : GlobalAccess s) (ok : Reach cfg sock) (atS : SocketAt s sock)
    (route : SendRoute s cfg) (phase : sock.phase = .opening ∨ sock.phase = .sentSyn)
    (size : (memLoad s.external Global.rcv_len 64).toNat ≤ 65536)
    (height : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ t win, ProtectedWalk s t ∧ ControlCall s t (n+19) vs 0x392 sock.seed.sequence.toBitVec 2 ∧
      GlobalAccess t ∧ SocketAt t sock ∧ SendRoute t cfg ∧
      SendArgs t (synStamp sock win) [] ∧ StampAt t (synStamp sock win) ∧
      Segment cfg sock (.syn win) (packet cfg (synStamp sock win) []) := by
  obtain ⟨t,path,h⟩ := protectedSynCall p (a.read (by decide)) height
  have live : sock.phase ≠ .idle := by rcases phase with e|e <;> simp [e]
  change ControlCall s t (n+19) vs 0x392 (memLoad s.external Global.iss 32) 2 at h
  rw [atS.iss live] at h
  obtain ⟨access,atT,rt⟩ := h.keep a ok atS route
  have low := h.lower
  have high := Nat.le_of_lt (stackPtr s).isLt
  have nsz : (memLoad t.external rcvLength 64).toNat ≤ 65536 := by
    rw [loadBefore h.delta _ _ (Nat.le_trans (by decide) low) (by omega)]
    exact size
  let room := min (65536 - (memLoad t.external rcvLength 64).toNat) 16384
  let win := UInt16.ofBitVec (BitVec.ofNat 16 room)
  refine ⟨t,win,path,h,access,atT,rt,SendArgs.empty _ ?_ ?_ h.length,
    ⟨atT.port live,atT.tx,?_,nsz,?_⟩,Segment.syn phase win⟩
  · change dword t 7 = BitVec.ofNat 32 sock.seed.sequence.toNat
    rw [dword,h.sequence,toBits]
    simp
  · rw [dword,h.bits]; rfl
  · rw [ite_eq_left (show (synStamp sock win).flags &&& 16 = 0 from
      (by decide : (2 : UInt8) &&& 16 = 0))]
    rfl
  · change (BitVec.ofNat 16 room).toNat = room
    have bound : room ≤ 16384 := Nat.min_le_right _ _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem protectedEnterFin (p : Fr s 0xbfd (n+20) vs)
    (a : GlobalAccess s) (ok : Reach cfg sock) (atS : SocketAt s sock)
    (route : SendRoute s cfg) (phase : sock.phase = .online) (atPeer : PeerAt s peer)
    (height : Launch.Machine.srcEnd + 8 ≤ (stackPtr s).toNat) :
    ∃ t, ProtectedWalk s t ∧ ControlCall s t (n+19) vs 0xc11 sock.q.nxt.toBitVec 17 ∧
      GlobalAccess t ∧ SocketAt t sock ∧ SendRoute t cfg ∧ PeerAt t peer ∧
      SendArgs t (finStamp sock peer) [] ∧ StampAt t (finStamp sock peer) ∧
      Segment cfg sock (.fin peer.rcvNxt peer.window) (packet cfg (finStamp sock peer) []) := by
  obtain ⟨t,path,h⟩ := protectedFinCall p (a.read (by decide)) height
  change ControlCall s t (n+19) vs 0xc11 (memLoad s.external Global.snd_nxt 32) 17 at h
  rw [(atS.queue phase).nxt] at h
  obtain ⟨access,atT,rt⟩ := h.keep a ok atS route
  have active : sock.phase ≠ .idle := by simp [phase]
  have q := atPeer.keep h.delta
    ⟨.inl (Nat.le_trans (by decide) h.lower),.inl (Nat.le_trans (by decide) h.lower),
     .inl (Nat.le_trans (by decide) h.lower),.inl (Nat.le_trans (by decide) h.lower)⟩
  refine ⟨t,path,h,access,atT,rt,q,SendArgs.empty _ ?_ ?_ h.length,
    ⟨atT.port active,atT.tx,?_,q.size,q.window⟩,Segment.fin phase peer.rcvNxt peer.window⟩
  · change dword t 7 = BitVec.ofNat 32 sock.q.nxt.toNat
    rw [dword,h.sequence,toBits]
    simp
  · rw [dword,h.bits]; rfl
  · rw [ite_eq_right (show (finStamp sock peer).flags &&& 16 ≠ 0 from
      (by decide : (17 : UInt8) &&& 16 ≠ 0))]
    change BitVec.ofNat 32 peer.rcvNxt.toNat = memLoad t.external Global.rcv_nxt 32
    rw [q.rcvNxt,toBits]

end JobChannel.HTTPS.Agent.ServiceElf.Transport.ConnectTrace
