import Harness.Proofs.ProcessTransportPollBranch
import Harness.Proofs.ProcessTransportCertStore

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

theorem ackFlag (p : At s 0x9c3) :
    ∃ t, (CertPath s t 0x9b1 ∨ CertPath s t 0x9c8) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,_⟩ := (CertPath.start p).plain (op := op9c3 p.wide) 0x9c6
    (pinned9c3 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := op9c6 p.wide) 0x9b1 0x9c8 4
    (pinned9c6 p.wide) pa.ip rfl rfl
  refine ⟨t,?_,gt.trans ga⟩
  split at pt
  · exact .inl pt
  · exact .inr pt

theorem dataOrFin (p : At s 0x9f4) :
    ∃ t, (CertPath s t 0x9b1 ∨ CertPath s t 0x9fe) ∧ Keep s t [0] := by
  obtain ⟨a,pa,ga,_⟩ := (CertPath.start p).plain (op := op9f4 p.wide) 0x9f7
    (pinned9f4 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.branch (op := op9f7 p.wide) 0x9fe 0x9f9 5
    (pinned9f7 p.wide) pa.ip rfl rfl
  split at pb
  · exact ⟨b,.inr pb,fun j _ => congrFun (gb.trans ga) j⟩
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op9f9 p.wide) 0x9fc 0 _
    (pinned9f9 p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.branch (op := op9fc p.wide) 0x9b1 0x9fe 4
    (pinned9fc p.wide) pc.ip rfl rfl
  refine ⟨t,?_,?_⟩
  · split at pt
    · exact .inl pt
    · exact .inr pt
  intro r free
  rw [gt,gc,gb,ga,setReg,ite_eq_right (by simpa using free)]

theorem inOrder (p : At s 0x9fe) (access : GlobalAccess s) :
    ∃ t, (CertPath s t 0xa94 ∨ CertPath s t 0xa0b) ∧ gpr t = gpr s := by
  obtain ⟨a,pa,ga,_⟩ := (CertPath.start p).plain (op := op9fe p.wide) 0xa05
    (pinned9fe p.wide) ⟨p.ip,access.read (x := Global.rcv_nxt) (by decide)⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.branch (op := opa05 p.wide) 0xa94 0xa0b 5
    (pinneda05 p.wide) pa.ip rfl rfl
  refine ⟨t,?_,gt.trans ga⟩
  split at pt
  · exact .inl pt
  · exact .inr pt

def duplicateStat : Word := 0x10002f2f8

theorem duplicate [Separate σ] (p : At s 0xa94) (access : GlobalAccess s) :
    ∃ t, At t 0xa9b ∧
      PacketStore s t 0xa9b duplicateStat (memLoad s.external duplicateStat 64 + 1) :=
  packetStore (op := opa94 p.wide) p 0xa9b _ _
    (access.write (x := duplicateStat) (n := 8) (by decide)) (by decide) (pinneda94 p.wide)
    ⟨p.ip,access.write (x := duplicateStat) (by decide),
      access.rmw (x := duplicateStat) (by decide)⟩ rfl rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
