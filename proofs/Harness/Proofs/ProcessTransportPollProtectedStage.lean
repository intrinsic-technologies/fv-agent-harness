import Harness.Proofs.ProcessTransportPollStableWalk
import Harness.Proofs.ProcessTransportPollProtectedOptions
import Harness.Proofs.ProcessTransportPollProtectedWindow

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
open JobChannel.Network.TCP Kernel.Spec.PacketFilter

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {z : Socket} {cfg : FilterConfig} {top depth i : Nat}

theorem stage [Separate σ] [StackModel σ] (p : At s 0x8f9) (access : GlobalAccess s)
    (packet : PacketAt s) (route : SendRoute s cfg) (sock : SocketAt s z)
    (reach : Reach cfg z) (syn : z.phase = .sentSyn)
    (ack : dword s 7 = memLoad s.external Global.iss 32 + 1)
    (size : (memLoad s.external rcv_len 64).toNat ≤ 65536) (high : floor ≤ top) :
    ∃ t, PollWalk 0x100060130 s t ∧ (Poll.Parsed s t 0xb9a ∨ Staged s t cfg z top depth) := by
  obtain ⟨a,err|⟨pa,pos,bound⟩⟩ := options p access packet
  · exact ⟨a,err.walk,.inl err.forget⟩
  have aa := access.keep pa.delta
  obtain ⟨t,path,pt⟩ := install pa.toAt aa (packet.keep pa.keep)
  have len : (memLoad a.external rcv_len 64).toNat ≤ 65536 := by
    rw [loadAcross (x := rcv_len) (bits := 64) pa.delta (by decide) (by decide)]
    exact size
  have seq : dword a 7 = memLoad a.external Global.iss 32 + 1 := by
    rw [loadAcross (x := Global.iss) (bits := 32) pa.delta (by decide) (by decide),
      dword,pa.keep 7 (by decide)]
    exact ack
  obtain ⟨online,edi⟩ := pt.socket (sock.keep reach.tracked.valid.1 pa.delta (by decide))
    reach syn seq
  refine ⟨t,pa.walk.join path,.inr ⟨pt.toAt,
    CertWalk.join (zone := SiteScope.all) (CleanProtectedWalk.forgetWalk pa.walk.walk) pt.walk,?_,
    (Writes.net pa.delta high).join (Writes.net pt.delta high),aa.keep pt.delta,
    (pa.forget.route route).keep pt.delta (by decide),online,pt.peer len pos bound,edi⟩⟩
  intro r free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  refine Eq.trans (pt.keep r ?_) (pa.keep r ?_)
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨free.1,free.2.2.2⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨free.1,free.2.1,free.2.2.1⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll.Trace
