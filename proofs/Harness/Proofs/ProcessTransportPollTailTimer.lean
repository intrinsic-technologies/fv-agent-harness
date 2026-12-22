import Harness.Proofs.ProcessTransportPollTailSpec
import Harness.Proofs.ProcessTransportPollRewind

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Http.Cpu ServiceElf.Ops Global
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter (FilterConfig)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] [Separate σ] {s root : X86.State σ} {cfg : FilterConfig} {z z₀ : Socket}
    {n : Nat} {vs : List Word}

theorem Point.rewind (h : Point root s cfg z₀ z 0xb36 n vs) (online : z.phase = .online) :
    ∃ t, CertWalk s t ∧ Point root t cfg z₀ (pollOnce cfg z .timeout) 0xb42 n vs := by
  obtain ⟨t,pt,path,k,delta,sock,reach⟩ := pollRewind h.pos h.access h.socket online h.reach
  have saved : Kept s t := fun j hj => k j
    ((show ∀ r ∈ preserved, r ∉ ([0] : List Reg) by decide) j hj)
  obtain ⟨peer,params⟩ := h.peer online
  have params' := params.keep delta (by decide)
  exact ⟨t,path,⟨h.access.keep delta,h.route.keep delta (by decide),reach,sock,.inr online,
    params'.size,fun _ => ⟨peer,params'⟩⟩,
    h.here.net pt (k 4 (by decide)) saved delta,h.writes.join (.net delta h.high),
    h.same.trans (.poll cfg z .timeout),fun _ => online,
    fun dead => Dead.keep (h.dead dead) delta (.inr (by decide))⟩

theorem Point.backoff (h : Point root s cfg z₀ z 0xb42 n vs) :
    ∃ t, CertWalk s t ∧ Point root t cfg z₀ z 0xb5f n vs := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start h.pos).edit (op := opb42 h.pos.wide) 0xb49 0 _
    (pinnedb42 h.pos.wide) ⟨h.pos.ip,h.access.read (x := rto_ns) (by decide)⟩ rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := opb49 pa.wide) 0xb4c 0 _
    (pinnedb49 pa.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opb4c pb.wide) 0xb51 1 _
    (pinnedb4c pb.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd,_⟩ := pc.plain (op := opb51 pc.wide) 0xb54
    (pinnedb51 pc.wide) pc.ip rfl rfl
  obtain ⟨e,pe,ge⟩ := pd.edit (op := opb54 pd.wide) 0xb58 0
    (if cond d 3 then gpr d 1 else gpr d 0) (pinnedb54 pd.wide) pd.ip rfl rfl
  have qe := h.readOnly pe (by change gpr e 4 = _; rw [ge,gd,gc,gb,ga]; rfl)
    (by rw [ge,gd,gc,gb,ga]; rfl)
  have slot : DataWritable e rto_ns 8 := qe.access.write (by decide)
  obtain ⟨t,pt,w⟩ := packetStore (op := opb58 pe.wide) pe.toAt 0xb5f rto_ns
    (gpr e 0) slot (by decide) (pinnedb58 pe.wide) ⟨pe.ip,slot⟩ rfl rfl
  exact ⟨t,pe.walk.join (.one w.cert),
    qe.net pt (congrFun w.regs 4) (fun j _ => congrFun w.regs j) w.change⟩

theorem Point.setDeadline (h : Point root s cfg z₀ z 0xb64 n vs) :
    ∃ t, CertWalk s t ∧ Point root t cfg z₀ z 0xb72 n vs := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start h.pos).edit (op := opb64 h.pos.wide) 0xb6b 0 _
    (pinnedb64 h.pos.wide) ⟨h.pos.ip,h.access.read (x := rto_ns) (by decide)⟩ rfl rfl
  have qa := h.readOnly pa (by change gpr a 4 = _; rw [ga]; rfl) (by rw [ga]; rfl)
  have slot : DataWritable a rto_deadline 8 := qa.access.write (by decide)
  obtain ⟨t,pt,w⟩ := packetStore (op := opb6b pa.wide) pa.toAt 0xb72 rto_deadline
    (gpr a 0) slot (by decide) (pinnedb6b pa.wide) ⟨pa.ip,slot⟩ rfl rfl
  exact ⟨t,pa.walk.join (.one w.cert),
    qa.net pt (congrFun w.regs 4) (fun j _ => congrFun w.regs j) w.change⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
