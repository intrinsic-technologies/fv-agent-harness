import Harness.Proofs.ProcessTransportPollOps
import Harness.Proofs.ProcessTransportCertStore
import Harness.Proofs.ProcessTransportCursorAccess

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

theorem rxStatus (p : At s 0x797) :
    ∃ t, (CertPath s t 0xab9 ∨ CertPath s t 0xb03 ∨ CertPath s t 0x7b0) ∧
      gpr t = gpr s := by
  obtain ⟨a,pa,ga,_⟩ := (CertPath.start p).plain (op := op797 p.wide) 0x79b
    (pinned797 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op79b p.wide) 0xab9 0x7a1 4
    (pinned79b p.wide) pa.ip rfl rfl
  split at pb
  · exact ⟨b,.inl pb,gb.trans ga⟩
  obtain ⟨c,pc,gc,_⟩ := pb.plain (op := op7a1 p.wide) 0x7a4
    (pinned7a1 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.branch (op := op7a4 p.wide) 0xab9 0x7aa 4
    (pinned7a4 p.wide) pc.ip rfl rfl
  have keep := gd.trans (gc.trans (gb.trans ga))
  split at pd
  · exact ⟨d,.inl pd,keep⟩
  obtain ⟨t,pt,gt⟩ := pd.branch (op := op7aa p.wide) 0xb03 0x7b0 8
    (pinned7aa p.wide) pd.ip rfl rfl
  refine ⟨t,.inr ?_,gt.trans keep⟩
  split at pt
  · exact .inl pt
  · exact .inr pt

def received : Word := 0x10002f2e0
def dropped : Word := 0x10002f2e8

theorem countReceive [Separate σ] (p : At s 0x7b0) (access : GlobalAccess s) :
    ∃ t, At t 0x7b7 ∧ PacketStore s t 0x7b7 received (memLoad s.external received 64 + 1) :=
  packetStore (op := op7b0 p.wide) p 0x7b7 _ _ (access.write (x := received) (n := 8) (by decide))
    (by decide) (pinned7b0 p.wide) ⟨p.ip,access.write (x := received) (by decide),
      access.rmw (x := received) (by decide)⟩ rfl rfl

theorem countDrop [Separate σ] (p : At s 0x9aa) (access : GlobalAccess s) :
    ∃ t, At t 0x9b1 ∧ PacketStore s t 0x9b1 dropped (memLoad s.external dropped 64 + 1) :=
  packetStore (op := op9aa p.wide) p 0x9b1 _ _ (access.write (x := dropped) (n := 8) (by decide))
    (by decide) (pinned9aa p.wide) ⟨p.ip,access.write (x := dropped) (by decide),
      access.rmw (x := dropped) (by decide)⟩ rfl rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
