import Harness.Proofs.ProcessTransportBioOps
import Harness.Proofs.ProcessTransportCursorAccess
import Harness.Proofs.ProcessTransportCursorWalk

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Network.TCP
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s : X86.State σ} {q : Queue}

theorem lengthGuard (p : At s 0xc49) :
    ∃ t, CertPath s t (if gpr s 6 == 0 then 0xcda else 0xc55) ∧
      gpr t = setReg (gpr s) 14 (gpr s 6) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opc49 p.wide) 0xc4c 14 (gpr s 6)
    (pinnedc49 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb,eb⟩ := pa.plain (op := opc4c p.wide) 0xc4f
    (pinnedc4c p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.branch (op := opc4f p.wide) 0xcda 0xc55 4
    (pinnedc4f p.wide) pb.ip rfl rfl
  have z : (CoreTransfer.status b).ZF = ((gpr a 6 &&& gpr a 6) == 0) := eb.flags.2.2.2.1
  rw [CoreTransfer.cond,condHolds_4,z,BitVec.and_self,ga] at pt
  exact ⟨t,pt,gt.trans (gb.trans ga)⟩

theorem initialArgs (p : At s 0xc55) (m : GlobalAccess s) (a : QueueAt s q) :
    ∃ t, CertPath s t 0xc69 ∧ Keep s t [1,2,7,13] ∧
      gpr t 2 = gpr s 7 ∧ gpr t 7 = BitVec.ofNat 64 q.buf.length ∧
      gpr t 13 = 0 ∧ gpr t 1 = Global.sndbuf := by
  obtain ⟨x,px,gx⟩ := (CertPath.start p).edit (op := opc55 p.wide) 0xc58 2 (gpr s 7)
    (pinnedc55 p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := px.edit (op := opc58 p.wide) 0xc5f 7
    (memLoad x.external Global.snd_len 64) (pinnedc58 p.wide)
    ⟨px.ip,(m.read (x := Global.snd_len) (n := 8) (by decide)).of_external_eq px.mem⟩ rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := opc5f p.wide) 0xc62 13
    ((dword b 13 ^^^ dword b 13).setWidth 64) (pinnedc5f p.wide) pb.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pc.edit (op := opc62 p.wide) 0xc69 1 Global.sndbuf
    (pinnedc62 p.wide) pc.ip rfl rfl
  rw [px.mem,a.len] at gb
  rw [BitVec.xor_self] at gc
  refine ⟨t,pt,?_,by rw [gt,gc,gb,gx]; rfl,by rw [gt,gc,gb]; rfl,
    by rw [gt,gc]; rfl,by rw [gt]; rfl⟩
  intro r free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gc,gb,gx]
  simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2,ite_false]

omit [DataModel σ] in
theorem zeroCode (p : At s 0xcda) :
    ∃ t, CertPath s t 0xcdc ∧ gpr t = setReg (gpr s) 0 0 := by
  obtain ⟨t,pt,gt⟩ := (CertPath.start p).edit (op := opcda p.wide) 0xcdc 0
    ((dword s 0 ^^^ dword s 0).setWidth 64) (pinnedcda p.wide) p.ip rfl rfl
  rw [BitVec.xor_self] at gt
  exact ⟨t,pt,gt⟩

variable [StackModel σ]

theorem errorCode (p : At s 0xcd1) :
    ∃ t, CertPath s t 0xcdc ∧ gpr t = setReg (gpr s) 0 0xffffffffffffffff := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opcd1 p.wide) 0xcd8 0 0xffffffffffffffff
    (pinnedcd1 p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := opcd8 p.wide) 0xcdc
    (pinnedcd8 p.wide) pa.ip rfl rfl
  exact ⟨t,pt,gt.trans ga⟩

theorem successCode (p : At s 0xccc) :
    ∃ t, CertPath s t 0xcdc ∧ gpr t = setReg (gpr s) 0 (gpr s 14) := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := opccc p.wide) 0xccf 0 (gpr s 14)
    (pinnedccc p.wide) p.ip rfl rfl
  obtain ⟨t,pt,gt,_⟩ := pa.plain (op := opccf p.wide) 0xcdc
    (pinnedccf p.wide) pa.ip rfl rfl
  exact ⟨t,pt,gt.trans ga⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Bio
