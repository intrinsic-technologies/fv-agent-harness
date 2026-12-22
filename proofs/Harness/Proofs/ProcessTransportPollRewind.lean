import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportPollOps
import Harness.Proofs.ServiceHttpSetup
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ProcessTransportCursorQueue
import Harness.Proofs.Headline.TransportTracked

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Global
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s t : X86.State σ} {z : Socket} {cfg : FilterConfig}

theorem pollRewind (p : At s 0xb36) (access : GlobalAccess s)
    (socket : SocketAt s z) (online : z.phase = .online) (reach : Reach cfg z) :
    ∃ t, At t 0xb42 ∧ CertWalk s t ∧ Keep s t [0] ∧
      Binary.Change s t snd_nxt.toNat (snd_nxt.toNat+4) ∧
      SocketAt t (_root_.Harness.Proofs.Headline.Transport.step cfg z (.poll .timeout)) ∧ Reach cfg (_root_.Harness.Proofs.Headline.Transport.step cfg z (.poll .timeout)) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opb36 p.wide) 0xb3c 0
    ((memLoad s.external snd_una 32).setWidth 64) (pinnedb36 p.wide)
    ⟨p.ip,access.read (x := snd_una) (by decide)⟩ rfl rfl
  have slot : DataWritable a snd_nxt 4 := (access.same pa.mem).write (by decide)
  obtain ⟨t,pt,w⟩ := packetStore (op := opb3c p.wide) pa.toAt 0xb42 snd_nxt (dword a 0) slot
    (by decide) (pinnedb3c p.wide) ⟨pa.ip,slot⟩ rfl rfl
  have delta : Binary.Change s t snd_nxt.toNat (snd_nxt.toNat + 4) :=
    (Binary.Change.still pa.mem).then w.change
  have value : memLoad t.external snd_nxt 32 = memLoad s.external snd_una 32 := by
    rw [readBack w.toPutBlock (by decide) (by decide),dword,ga]
    change ((memLoad s.external snd_una 32).setWidth 64).setWidth 32 = _
    simp
  have queue := (socket.queue online).rewind reach.tracked.valid.1 delta value
  refine ⟨t,pt,pa.walk.join (CertWalk.one w.cert),?_,delta,?_,.next (.poll .timeout) reach online⟩
  · intro j free
    rw [w.regs,ga,setReg,ite_eq_right (by simpa using free)]
  · change SocketAt t { z with q := z.q.rewind }
    refine ⟨(loadAcross (x := net_stats) (bits := 64) delta (by decide) (.inr (by decide))).trans socket.tx,
      ?_,fun h => (loadAcross (x := lport) (bits := 16) delta (by decide) (.inl (by decide))).trans
        (socket.port h),
      fun h => (loadAcross (x := iss) (bits := 32) delta (by decide) (.inl (by decide))).trans
        (socket.iss h),?_,fun _ => queue⟩
    · unfold StateAt
      rw [loadAcross (x := Global.state) (bits := 32) delta (by decide) (.inr (by decide))]
      exact socket.state
    · simp [online]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
