import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollFill
import Harness.Proofs.ProcessTransportPollProtectedRoom
import Harness.Proofs.ProcessTransportPollProtectedReceived

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {cfg : FilterConfig} {z : Socket} {peer : Peer}

structure RingCopied (s t : X86.State σ) : Prop extends At t 0xa54 where
  walk : PollWalk 0x100060130 s t
  sp : stackPtr t = stackPtr s
  keep : Kept s t
  delta : Binary.Change s t rcvbuf.toNat (rcvbuf.toNat+65536)
  sum : (gpr t 1).toNat + (gpr t 0).toNat =
    min ((memLoad s.external rcv_len 64).toNat + (gpr s 15).toNat) 65536

theorem fill [Separate σ] (p : At s 0xa0b) (access : GlobalAccess s)
    (pkt : Payload (gpr s 10) (gpr s 13) (gpr s 15))
    (size : (memLoad s.external rcv_len 64).toNat ≤ 65536) :
    ∃ t, RingCopied s t := by
  obtain ⟨a,pa,ka,used,num⟩ := selectRoom p access size
  have packet : Payload (gpr a 10) (gpr a 13) (gpr a 15) := by
    rw [ka 10 (by decide),ka 13 (by decide),ka 15 (by decide)]
    exact pkt
  obtain ⟨b,branch,kb⟩ := ringStart pa.toAt (access.same pa.mem) packet
    (by rw [ka 15 (by decide),num]; exact Nat.min_le_left _ _)
  have sp : stackPtr b = stackPtr s := (kb 4 (by decide)).trans (ka 4 (by decide))
  have kept : Kept s b := by
    intro r hr
    have out := (show ∀ j ∈ preserved, j ∉ ([2,6,9,10] : List Reg) ∧
      j ∉ ([0,1] : List Reg) by decide) r hr
    exact (kb r out.1).trans (ka r out.2)
  have bound : (gpr b 1).toNat + (gpr b 0).toNat =
      min ((memLoad s.external rcv_len 64).toNat + (gpr s 15).toNat) 65536 := by
    rw [kb 1 (by decide),kb 0 (by decide),num,used]
    omega
  rcases branch with done | ⟨pb,ring⟩
  · exact ⟨b,done.toAt,pa.pollNet.join done.pollNet,sp,kept,.still (done.mem.trans pa.mem),bound⟩
  obtain ⟨t,pt,walk,k,d⟩ := ringLoop pb.toAt ring (access.same (pb.mem.trans pa.mem))
  refine ⟨t,pt,pa.pollNet.join (pb.pollNet.join walk),(k 4 (by decide)).trans sp,?_,
    (Binary.Change.still (pb.mem.trans pa.mem)).then d,?_⟩
  · intro r hr
    exact (k r ((show ∀ j ∈ preserved, j ∉ ([6,7,8] : List Reg) by decide) r hr)).trans
      (kept r hr)
  · rw [k 1 (by decide),k 0 (by decide)]; exact bound

structure Filled (s t : X86.State σ) (z : Socket) : Prop extends At t 0xa6f where
  walk : PollWalk 0x100060130 s t
  sp : stackPtr t = stackPtr s
  keep : Kept s t
  delta : Binary.Change s t rcv_len.toNat (rcv_nxt.toNat+4)
  socket : SocketAt t z
  state : memLoad t.external Global.state 32 = memLoad s.external Global.state 32
  peer : ∃ p, PeerAt t p
  used : (memLoad t.external rcv_len 64).toNat =
    min ((memLoad s.external rcv_len 64).toNat + (gpr s 15).toNat) 65536

theorem receiveData [Separate σ] (p : At s 0xa0b) (access : GlobalAccess s)
    (pkt : Payload (gpr s 10) (gpr s 13) (gpr s 15))
    (params : PeerAt s peer) (sock : SocketAt s z) (reach : Reach cfg z) :
    ∃ t, Filled s t z := by
  obtain ⟨a,cp⟩ := fill p access pkt params.size
  obtain ⟨t,path,st⟩ := updateReceived cp.toAt (access.keep cp.delta)
    (by rw [cp.sum]; exact Nat.min_le_right _ _)
  obtain ⟨b,c,len,nxt,stat⟩ := st.stores
  have delta : Binary.Change s t rcv_len.toNat (rcv_nxt.toNat+4) :=
    (cp.delta.expand (by decide) (by decide)).then
      ((len.expand (by decide) (by decide)).then
      ((nxt.expand (by decide) (by decide)).then (stat.expand (by decide) (by decide))))
  have cap := reach.tracked.valid.1
  have atT := (((sock.keep cap cp.delta (by decide)).keep cap len (by decide)).keep cap
    nxt (by decide)).keep cap stat (by decide)
  have used := st.size.trans cp.sum
  refine ⟨t,st.toAt,cp.walk.join path,(st.keep 4 (by decide)).trans cp.sp,?_,
    delta,atT,?_,?_,used⟩
  · intro r hr
    exact (st.keep r ((show ∀ j ∈ preserved, j ∉ ([1,11] : List Reg) by decide) r hr)).trans
      (cp.keep r hr)
  · rw [loadAcross (x := Global.state) (bits := 32) stat (by decide) (by decide),
      loadAcross (x := Global.state) (bits := 32) nxt (by decide) (by decide),
      loadAcross (x := Global.state) (bits := 32) len (by decide) (by decide),
      loadAcross (x := Global.state) (bits := 32) cp.delta (by decide) (by decide)]
  · let free := 65536 - (memLoad t.external rcv_len 64).toNat
    let next : Peer := ⟨UInt32.ofBitVec (memLoad t.external rcv_nxt 32),
      (min free 16384).toUInt16,peer.peerMss,peer.peerWnd⟩
    refine ⟨next,rfl,by rw [used]; exact Nat.min_le_right _ _,?_,
      (loadAcross (x := peer_mss) (bits := 16) delta (by decide) (by decide)).trans params.mss,
      params.pos,params.bound,?_⟩
    · exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.min_le_right free 16384)
        (by decide : 16384 < 65536))
    · rw [loadAcross (x := peer_wnd) (bits := 32) stat (by decide) (by decide),
        loadAcross (x := peer_wnd) (bits := 32) nxt (by decide) (by decide),
        loadAcross (x := peer_wnd) (bits := 32) len (by decide) (by decide),
        loadAcross (x := peer_wnd) (bits := 32) cp.delta (by decide) (by decide)]
      exact params.wnd

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
