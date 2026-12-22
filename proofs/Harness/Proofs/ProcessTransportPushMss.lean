import Harness.Proofs.ProcessTransportPushIdle
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu JobChannel.Network.TCP

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {q : Queue}

open _root_.Harness.Proofs.Headline.Transport (Peer)

omit [Bindings] in
private theorem minWord (x y : Word) :
    (if !decide (x.toNat < y.toNat) then y else x).toNat = min x.toNat y.toNat := by
  by_cases less : x.toNat < y.toNat
  · rw [decide_eq_true less,Nat.min_eq_left (Nat.le_of_lt less)]; rfl
  · rw [decide_eq_false less,Nat.min_eq_right (Nat.le_of_not_lt less)]; rfl

theorem pushMss {peer : Peer} (p : At s 0xd4a) (access : GlobalAccess s)
    (peerAt : PeerAt s peer) (len : (gpr s 0).toNat = q.buf.length)
    (used : (gpr s 2).toNat = q.flight)
    (room : (gpr s 1).toNat = min peer.peerWnd.toNat 32768 - q.flight)
    (live : q.flight < q.buf.length) (avail : q.flight < min peer.peerWnd.toNat 32768) :
    ∃ t, CertPath s t 0xd65 ∧ Keep s t [0,6,14] ∧
      (gpr t 14).toNat = q.count peer.peerMss peer.peerWnd ∧
      0 < q.count peer.peerMss peer.peerWnd := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opd4a p.wide) 0xd4d 0
    (gpr s 0 - gpr s 2) (pinnedd4a p.wide) p.ip rfl rfl
  have aa := access.same pa.mem
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opd4d p.wide) 0xd54 6
    ((memLoad a.external Global.peer_mss 16).setWidth 64)
    (pinnedd4d p.wide) ⟨pa.ip,aa.read (x := Global.peer_mss) (by decide)⟩ rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := opd54 p.wide) 0xd57
    (pinnedd54 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opd57 p.wide) 0xd5b 0
    (if cond c 3 then gpr c 6 else gpr c 0) (pinnedd57 p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.plain (op := opd5b p.wide) 0xd5e
    (pinnedd5b p.wide) pd.ip rfl rfl
  obtain ⟨f,pf,gf,ef⟩ := pe.editEffect (op := opd5e p.wide) 0xd61 14
    (gpr e 0) (pinnedd5e p.wide) pe.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pf.edit (op := opd61 p.wide) 0xd65 14
    (if cond f 3 then gpr f 1 else gpr f 14) (pinnedd61 p.wide) pf.ip rfl rfl
  have unsent : (gpr b 0).toNat = q.buf.length - q.flight := by
    rw [gb,ga]
    change (gpr s 0 - gpr s 2).toNat = _
    rw [BitVec.toNat_sub_of_le (by change (gpr s 2).toNat ≤ (gpr s 0).toNat; rw [len,used]; omega),len,used]
  have mss : (gpr b 6).toNat = peer.peerMss.toNat := by
    rw [gb,pa.mem,peerAt.mss]
    change (peer.peerMss.toBitVec.setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide)]; rfl
  have first : (gpr d 0).toNat = min (q.buf.length - q.flight) peer.peerMss.toNat := by
    have flags : CoreTransfer.status c = cmpSpec (gpr b 0) (gpr b 6) := sameFlags ec.flags
    have value : gpr d 0 = if cond c 3 then gpr b 6 else gpr b 0 := by rw [gd,gc]; rfl
    rw [value,CoreTransfer.cond,condHolds_3,flags,Refine.cmpSpec_CF,minWord,unsent,mss]
  have second : (gpr t 14).toNat = min (gpr d 0).toNat (gpr d 1).toNat := by
    have flags : CoreTransfer.status e = cmpSpec (gpr d 0) (gpr d 1) := sameFlags ee.flags
    have same : CoreTransfer.status f = CoreTransfer.status e :=
      ef.agrees.agree .flags (by change _ ∉ [Component.reg 14,.rip]; decide) rfl
    have value : gpr t 14 = if cond f 3 then gpr d 1 else gpr d 0 := by
      rw [gt,gf,ge]; rfl
    rw [value,CoreTransfer.cond,condHolds_3,same,flags,Refine.cmpSpec_CF,minWord]
  have remaining : gpr d 1 = gpr s 1 := by rw [gd,gc,gb,ga]; rfl
  refine ⟨t,pt,?_,?_,?_⟩
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    simp only [gt,gf,ge,gd,gc,gb,ga,setReg,free.1,free.2.1,free.2.2,ite_false]
  · rw [second,first,remaining,room,Queue.count,Nat.min_eq_left peerAt.bound]
    omega
  · have := peerAt.pos
    unfold Queue.count
    omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport
