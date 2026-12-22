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

omit [DataModel σ] in
theorem pushBase (p : At s 0xd28) :
    ∃ t, CertPath s t 0xd35 ∧ gpr t 12 = Global.sndbuf ∧ gpr t 15 = 32768 ∧
      Keep s t [12,15] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opd28 p.wide) 0xd2e 15 32768
    (pinnedd28 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := opd2e p.wide) 0xd35 12 Global.sndbuf
    (pinnedd2e p.wide) pa.ip rfl rfl
  refine ⟨t,pt,by rw [gt]; rfl,by rw [gt,ga]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  simp only [gt,ga,setReg,free.1,free.2,ite_false]

theorem pushWindow {peer : Peer} (p : At s 0xd35) (a : GlobalAccess s)
    (wnd : PeerAt s peer) (limit : gpr s 15 = 32768) (used : (gpr s 2).toNat = q.flight) :
    let room := min peer.peerWnd.toNat 32768
    ∃ t, CertPath s t (if room ≤ q.flight then 0xdd1 else 0xd4a) ∧
      (q.flight < room → (gpr t 1).toNat = room - q.flight) ∧ Keep s t [1] := by
  obtain ⟨b,pb,gb⟩ := (CertPath.start p).edit (op := opd35 p.wide) 0xd3b 1
    ((memLoad s.external Global.peer_wnd 32).setWidth 64)
    (pinnedd35 p.wide) ⟨p.ip,a.read (x := Global.peer_wnd) (by decide)⟩ rfl rfl
  obtain ⟨c,pc,gc,ec⟩ := pb.plain (op := opd3b p.wide) 0xd3e
    (pinnedd3b p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := opd3e p.wide) 0xd42 1
    ((if cond c 3 then dword c 15 else dword c 1).setWidth 64)
    (pinnedd3e p.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge,ee⟩ := pd.editEffect (op := opd42 p.wide) 0xd44 1
    ((dword d 1 - dword d 2).setWidth 64) (pinnedd42 p.wide) pd.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pe.branch (op := opd44 p.wide) 0xdd1 0xd4a 6
    (pinnedd44 p.wide) pe.ip rfl rfl
  have v : (dword b 1).toNat = peer.peerWnd.toNat := by
    unfold dword
    rw [gb,wnd.wnd]
    change (((peer.peerWnd.toBitVec.setWidth 32).setWidth 64).setWidth 32).toNat = _
    rw [CoreTransfer.low32,BitVec.toNat_setWidth_of_le (by decide)]
    rfl
  have l : (dword b 15).toNat = 32768 := by
    unfold dword
    rw [gb]
    change ((gpr s 15).setWidth 32).toNat = _
    rw [limit]; rfl
  have flag : cond c 3 = !decide (peer.peerWnd.toNat < 32768) := by
    have eq : CoreTransfer.status c = cmpSpec (dword b 1) (dword b 15) := sameFlags ec.flags
    rw [CoreTransfer.cond,condHolds_3,eq,Refine.cmpSpec_CF,v,l]
  have room : (dword d 1).toNat = min peer.peerWnd.toNat 32768 := by
    have u : dword d 1 = if cond c 3 then dword b 15 else dword b 1 := by
      unfold dword
      rw [gd]
      change (((if cond c 3 then dword c 15 else dword c 1).setWidth 64).setWidth 32) = _
      rw [CoreTransfer.low32]
      unfold dword
      rw [gc]
    rw [u,flag]
    by_cases small : peer.peerWnd.toNat < 32768
    · rw [decide_eq_true small,Nat.min_eq_left (Nat.le_of_lt small)]
      exact v
    · rw [decide_eq_false small,Nat.min_eq_right (Nat.le_of_not_lt small)]
      exact l
  have flight : (dword d 2).toNat = q.flight := by
    have fit : q.flight < 2^32 := (q.nxt - q.una).toBitVec.isLt
    unfold dword
    rw [gd,gc,gb]
    change ((gpr s 2).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,used,Nat.mod_eq_of_lt fit]
  have cmp : CoreTransfer.status e = cmpSpec (dword d 1) (dword d 2) := sameFlags ee.flags
  rw [CoreTransfer.cond,condHolds_6,cmp,Refine.cmpSpec_CF,cmpSpec_ZF,
    Refine.toNat_lt_or_beq,room,flight] at pt
  refine ⟨t,by simpa only [decide_eq_true_eq] using pt,?_,?_⟩
  · intro pos
    rw [gt,ge]
    change ((dword d 1 - dword d 2).setWidth 64).toNat = _
    rw [BitVec.toNat_setWidth_of_le (by decide),BitVec.toNat_sub_of_le
      (by change (dword d 2).toNat ≤ (dword d 1).toNat; rw [room,flight]; exact Nat.le_of_lt pos),room,flight]
  · intro j free
    simp only [List.mem_singleton] at free
    simp only [gt,ge,gd,gc,gb,setReg,free,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
