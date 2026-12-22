import Harness.Proofs.ProcessTransportCertStore
import X86Proofs.Refine.Lemma.Norm
import Harness.Proofs.ProcessTransportSendOps
import Harness.Proofs.ServiceHttpBuffer

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ}

def txf : Word := 0x10005f320
def localPort : Word := 0x10002f298

theorem portLoad (p : At s 0x54a) (rd : DataReadable s localPort 2) :
    ∃ t, CertPath s t 0x555 ∧
      (gpr t 1).setWidth 16 = (memLoad s.external localPort 16).rotateLeft 8 ∧
      Keep s t [1] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op54a p.wide) 0x551 1
    ((memLoad s.external localPort 16).setWidth 64) (pinned54a p.wide) ⟨p.ip,rd⟩ rfl rfl
  obtain ⟨t,pt,gt⟩ := pa.edit (op := op551 p.wide) 0x555 1
    (mergeGPR 16 (((gpr a 1).setWidth 16).rotateLeft 8) (gpr a 1))
    (pinned551 p.wide) pa.ip rfl rfl
  refine ⟨t,pt,?_,?_⟩
  · rw [gt,ga]
    simp only [setReg,ite_true,Refine.setWidth_mergeGPR _ _ (Nat.le_refl 16) (by decide),
      BitVec.setWidth_eq]
    simp
  · intro k free
    simp only [List.mem_singleton] at free
    rw [gt,ga]
    simp only [setReg,free,ite_false]

variable [Separate σ]

theorem putIp (p : At s 0x555) (w : DataWritable s (txf+24) 2) :
    ∃ t, At t 0x55c ∧ PacketStore s t 0x55c (txf+24) ((gpr s 7).setWidth 16) :=
  packetStore (op := op555 p.wide) p 0x55c _ _ w (by decide) (pinned555 p.wide) ⟨p.ip,w⟩ rfl rfl

theorem putPort (p : At s 0x55c) (w : DataWritable s (txf+34) 2) :
    ∃ t, At t 0x563 ∧ PacketStore s t 0x563 (txf+34) ((gpr s 1).setWidth 16) :=
  packetStore (op := op55c p.wide) p 0x563 _ _ w (by decide) (pinned55c p.wide) ⟨p.ip,w⟩ rfl rfl

theorem putTcp (p : At s 0x6c6) (w : DataWritable s (txf+50) 2) :
    ∃ t, At t 0x6cd ∧ PacketStore s t 0x6cd (txf+50) ((gpr s 0).setWidth 16) :=
  packetStore (op := op6c6 p.wide) p 0x6cd _ _ w (by decide) (pinned6c6 p.wide) ⟨p.ip,w⟩ rfl rfl

end JobChannel.HTTPS.Agent.ServiceElf.Transport
