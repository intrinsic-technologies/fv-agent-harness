import Harness.Proofs.ProcessTransportStore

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

def config : Word := 0x10002f280

omit [DataModel σ] in
theorem nextHopArgs (p : At s 0x45c) :
    ∃ t, CertPath s t 0x477 ∧
      gpr t 14 = gpr s 1 + (gpr s 3 <<< 1) + 54 ∧ gpr t 15 = txf ∧
      gpr t 7 = txf ∧ gpr t 6 = config+6 ∧ gpr t 2 = 6 ∧
      Keep s t [2,6,7,14,15] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op45c p.wide) 0x461 14
    (gpr s 1 + (gpr s 3 <<< 1) + 54) (pinned45c p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op461 p.wide) 0x468 15 txf
    (pinned461 p.wide) pa.ip rfl rfl
  obtain ⟨c,pc,gc⟩ := pb.edit (op := op468 p.wide) 0x46f 6 (config+6)
    (pinned468 p.wide) pb.ip rfl rfl
  obtain ⟨d,pd,gd⟩ := pc.edit (op := op46f p.wide) 0x474 2 6
    (pinned46f p.wide) pc.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pd.edit (op := op474 p.wide) 0x477 7 (gpr d 15)
    (pinned474 p.wide) pd.ip rfl rfl
  refine ⟨t,pt,?_,?_,?_,?_,?_,?_⟩
  · rw [gt,gd,gc,gb,ga]; rfl
  · rw [gt,gd,gc,gb]; rfl
  · rw [gt,gd,gc,gb]; rfl
  · rw [gt,gd,gc]; rfl
  · rw [gt,gd]; rfl
  · intro j free
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
    rw [gt,gd,gc,gb,ga]
    simp only [setReg,free.1,free.2.1,free.2.2.1,free.2.2.2.1,free.2.2.2.2,ite_false]

omit [DataModel σ] in
theorem nicMacArgs (p : At s 0x47c) :
    ∃ t, CertPath s t 0x48f ∧ gpr t 7 = txf+6 ∧ gpr t 6 = config ∧
      gpr t 2 = 6 ∧ Keep s t [2,6,7] := by
  obtain ⟨a,pa,ga⟩ := (CertPath.start p).edit (op := op47c p.wide) 0x483 6 config
    (pinned47c p.wide) p.ip rfl rfl
  obtain ⟨b,pb,gb⟩ := pa.edit (op := op483 p.wide) 0x48a 7 (txf+6)
    (pinned483 p.wide) pa.ip rfl rfl
  obtain ⟨t,pt,gt⟩ := pb.edit (op := op48a p.wide) 0x48f 2 6
    (pinned48a p.wide) pb.ip rfl rfl
  refine ⟨t,pt,by rw [gt,gb]; rfl,by rw [gt,gb,ga]; rfl,by rw [gt]; rfl,?_⟩
  intro j free
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at free
  rw [gt,gb,ga]
  simp only [setReg,free.1,free.2.1,free.2.2,ite_false]

end JobChannel.HTTPS.Agent.ServiceElf.Transport
